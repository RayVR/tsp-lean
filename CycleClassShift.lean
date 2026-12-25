import CycleClassParity

/-!
# Translations of the three labels at a cubic vertex

Use a rotation of period three on the two ends of each edge.
Give each edge a nonzero three-bit value. The three values at a vertex sum to zero.
A translation at each vertex makes the two ends agree on an unordered pair.
-/

namespace RailBridge.CycleClasses

open Finset Module

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

def around (R : Equiv.Perm (I × Bool)) {A : Type} [Add A] (t : I × Bool → A)
    (p : I × Bool) := t p + t (R p) + t (R (R p))

omit [Fintype I] [DecidableEq I] in
theorem around_const (hR : ∀ p, R (R (R p)) = p) (t : I × Bool → Word) (p : I × Bool) :
    around R t (R p) = around R t p := by
  unfold around
  rw [hR]
  ac_rfl

private def translate (R : Equiv.Perm (I × Bool)) (f : I → Word) :
    ((I × Bool → Word) × (I → ZMod 2)) →ₗ[ZMod 2] (I → Word) where
  toFun y i := around R y.1 (i,true) + around R y.1 (i,false) + y.2 i • f i
  map_add' a b := by
    funext i
    simp only [around,Pi.add_apply,Prod.fst_add,Prod.snd_add,add_smul]
    ac_rfl
  map_smul' a b := by
    funext i
    simp only [around,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,
      smul_add,smul_eq_mul,mul_smul]

omit [DecidableEq I] in
private theorem around_sum (hR : ∀ p, R (R (R p)) = p)
    (a : I × Bool → Dual (ZMod 2) Word) (t : I × Bool → Word) :
    ∑ p, a p (around R t p) = ∑ p, (around R a p) (t p) := by
  have h1 : (∑ p, a p (t (R p))) = ∑ p, a (R (R p)) (t p) := by
    rw [← Equiv.sum_comp R (fun p => a (R (R p)) (t p))]
    simp only [hR]
  have h2 : (∑ p, a (R p) (t p)) = ∑ p, a p (t (R (R p))) := by
    rw [← Equiv.sum_comp R (fun p => a p (t (R (R p))))]
    simp only [hR]
  simp only [around,LinearMap.add_apply,map_add,sum_add_distrib,h1,h2]
  exact add_right_comm _ _ _

omit [DecidableEq I] in
private theorem around_total (R : Equiv.Perm (I × Bool)) (d : I × Bool → ZMod 2) :
    ∑ p, around R d p = ∑ p, d p := by
  simp only [around,sum_add_distrib,Equiv.sum_comp R d,
    Equiv.sum_comp R (fun p => d (R p)),cancel,zero_add]

omit [DecidableEq I] in
private theorem parity_sum (hR : ∀ p, R (R (R p)) = p) {f : I → Word}
    (hf : ∀ i, f i ≠ 0) (hs : ∀ p, around R (fun q => f q.1) p = 0)
    (a : I → Dual (ZMod 2) Word) (ha : ∀ i, a i (f i) = 0)
    (ht : ∀ p, around R (fun q => a q.1) p = 0) :
    ∑ p : I × Bool, a p.1 (f (R p).1) = 0 := by
  let d := fun p : I × Bool => a p.1 (f (R p).1)
  let u := fun p : I × Bool => live (a p.1)
  have h (p) : around R d p = around R u p := by
    simp only [around,d,u,hR]
    exact local_parity (hf _) (hf _) (hf _) (hs p) (ht p) (ha _) (ha _) (ha _)
  rw [← around_total R d, show around R d = around R u from funext h,around_total]
  simp only [u,Fintype.sum_prod_type,Fintype.sum_bool,cancel,sum_const_zero]

/-- The endpoint differences can be removed by local translations and edge flips. -/
theorem shifts (hR : ∀ p, R (R (R p)) = p) {f : I → Word}
    (hf : ∀ i, f i ≠ 0) (hs : ∀ p, around R (fun q => f q.1) p = 0) :
    ∃ (t : I × Bool → Word) (b : I → ZMod 2),
      (∀ p, t (R p) = t p) ∧
      ∀ i, t (i,true) + t (i,false) + b i • f i =
        f (R (i,true)).1 + f (R (i,false)).1 := by
  let L := translate R f
  let d (i : I) := f (R (i,true)).1 + f (R (i,false)).1
  suffices hd : d ∈ LinearMap.range L by
    obtain ⟨⟨t,b⟩,he⟩ := hd
    exact ⟨around R t,b,around_const hR t,congrFun he⟩
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let a (i : I) := φ.comp (LinearMap.single (ZMod 2) (fun _ : I => Word) i)
  have ev (x : I → Word) : φ x = ∑ i, a i (x i) := by
    conv => lhs; rw [← univ_sum_single x,map_sum]
    rfl
  have h (t : I × Bool → Word) (b : I → ZMod 2) :
      ∑ i, a i (around R t (i,true) + around R t (i,false) + b i • f i) = 0 :=
    (ev (L (t,b))).symm.trans ((Submodule.mem_dualAnnihilator _).mp hφ _ ⟨(t,b),rfl⟩)
  have ha (i : I) : a i (f i) = 0 := by
    simpa [around,Pi.single_apply,ite_smul,apply_ite] using h 0 (Pi.single i 1)
  have ht (p : I × Bool) : around R (fun q => a q.1) p = 0 := by
    apply LinearMap.ext
    intro x
    let t : I × Bool → Word := Pi.single p x
    have hz : (∑ q : I × Bool, a q.1 (around R t q)) = 0 := by
      simpa only [Fintype.sum_prod_type,Fintype.sum_bool,Pi.zero_apply,zero_smul,
        add_zero,map_add] using h t 0
    rw [around_sum hR (fun q => a q.1) t] at hz
    simpa [t,Pi.single_apply,apply_ite] using hz
  rw [ev]
  simpa only [d,map_add,Fintype.sum_prod_type,Fintype.sum_bool] using
    parity_sum hR hf hs a ha ht

#print axioms shifts

end RailBridge.CycleClasses
