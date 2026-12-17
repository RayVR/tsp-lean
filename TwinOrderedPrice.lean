import TwinOrder

/-!
The twin order adds two unit edges for each base vertex.
-/

namespace TwinOrder

open Finset OrderedCycle

noncomputable section

private theorem next_internal
    {V K : Type} (g : V ≃ K) (z : K → ℕ)
    (u : V) :
    next (key z (Equiv.prodCongr g (Equiv.refl Bool))) (u,false) (u,true) := by
  change next (fun q : V × Bool ↦ 2 * z (g q.1) + q.2.toNat) (u,false) (u,true)
  refine ⟨by simp,?_⟩
  intro w hw
  cases w.2 <;>
    simp only [Between,Prod.fst,Prod.snd,Bool.toNat_false,Bool.toNat_true] at hw <;> omega

private theorem next_cross
    {V K : Type} (g : V ≃ K) (z : K → ℕ) (hz : Function.Injective z)
    {u v : V} (huv : next (fun w ↦ z (g w)) u v) :
    next (key z (Equiv.prodCongr g (Equiv.refl Bool))) (u,true) (v,false) := by
  change next (fun q : V × Bool ↦ 2 * z (g q.1) + q.2.toNat) (u,true) (v,false)
  refine ⟨fun h ↦ huv.1 (congrArg Prod.fst h),?_⟩
  intro w hw
  apply huv.2 w.1
  have hne : z (g u) ≠ z (g v) := fun h ↦ huv.1 (g.injective (hz h))
  rcases w with ⟨w,s⟩
  cases s <;>
    simp only [Between,Prod.fst,Prod.snd,Bool.toNat_false,Bool.toNat_true] at hw ⊢ <;> omega

private theorem twin_next_iff
    {V K : Type} [Fintype V] [LinearOrder V]
    (hcard : 2 ≤ Fintype.card V) (g : V ≃ K) (z : K → ℕ)
    (hz : Function.Injective z) (u v : V × Bool) :
    next (key z (Equiv.prodCongr g (Equiv.refl Bool))) u v ↔
      (u.1 = v.1 ∧ u.2 = false ∧ v.2 = true) ∨
        (u.2 = true ∧ v.2 = false ∧ next (fun w ↦ z (g w)) u.1 v.1) := by
  have hf : Function.Injective (fun w ↦ z (g w)) := hz.comp g.injective
  have hkey := key_injective z hz (Equiv.prodCongr g (Equiv.refl Bool))
  rcases u with ⟨u,s⟩
  rcases v with ⟨v,t⟩
  constructor
  · intro huv
    cases hs : s
    · have hn := next_internal g z u
      have hv : (v,t) = (u,true) := next_unique _ hkey huv (by simpa [hs] using hn)
      cases hv
      exact Or.inl ⟨rfl,rfl,rfl⟩
    · obtain ⟨w,hw⟩ := exists_next hcard (fun q ↦ z (g q)) u
      have hn := next_cross g z hz hw
      have hv : (v,t) = (w,false) := next_unique _ hkey huv (by simpa [hs] using hn)
      cases hv
      exact Or.inr ⟨rfl,rfl,hw⟩
  · rintro (⟨hbase,hs,ht⟩|⟨hs,ht,hn⟩)
    · change u = v at hbase
      change s = false at hs
      change t = true at ht
      subst v
      subst s
      subst t
      exact next_internal g z u
    · change s = true at hs
      change t = false at ht
      change next (fun w ↦ z (g w)) u v at hn
      subst s
      subst t
      exact next_cross g z hz hn

/-- The twin-order price is the base directed price plus two units for each vertex. -/
theorem ordered_price
    {V K : Type} [Fintype V] [LinearOrder V]
    (hcard : 2 ≤ Fintype.card V)
    (g : V ≃ K) (z : K → ℕ) (hz : Function.Injective z)
    (c : V → V → ℝ) (hc : ∀ u, c u u = 0) :
    (∑ u : V × Bool, ∑ v : V × Bool,
      lift c u v *
        x (fun _ : Unit ↦ key z (Equiv.prodCongr g (Equiv.refl Bool))) u v ()) =
      2 * (Fintype.card V : ℝ) +
        ∑ u : V, ∑ v : V,
          c u v * x (fun _ : Unit ↦ z ∘ g) u v () := by
  classical
  let f : Unit → V → ℕ := fun _ ↦ z ∘ g
  let F : Unit → V × Bool → ℕ :=
    fun _ ↦ key z (Equiv.prodCongr g (Equiv.refl Bool))
  change (∑ u : V × Bool, ∑ v : V × Bool, lift c u v * x F u v ()) =
    2 * (Fintype.card V : ℝ) +
      ∑ u : V, ∑ v : V, c u v * x f u v ()
  have hf : ∀ ω, Function.Injective (f ω) := fun _ ↦ hz.comp g.injective
  have hrow (u : V) :
      (∑ s : Bool, ∑ v : V × Bool, lift c (u,s) v * x F (u,s) v ()) =
        2 + ∑ v : V, c u v * x f u v () := by
    rw [Fintype.sum_bool]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    simp only [x,F,f,Function.comp_apply,twin_next_iff hcard g z hz]
    have hx := x_row_sum hcard f hf u ()
    simp only [x,f,Function.comp_apply] at hx
    have hcount : ((univ.filter fun v : V => next (fun w ↦ z (g w)) u v).card : ℝ) = 1 := by
      simpa only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
        using hx
    simp only [lift,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
      and_false,and_true,false_and,true_and,if_false,if_true,hc]
    simp_rw [add_mul,sum_add_distrib]
    norm_num
    rw [hcount,hc]
    ring_nf
    rw [show z ∘ (g : V → K) = (fun w ↦ z (g w)) from rfl]
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [sum_add_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring

#print axioms ordered_price

end

end TwinOrder
