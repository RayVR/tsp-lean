import SwitchRing

/-!
# Circulant graph of degree 5

This file gives the bipartite five-regular graph with offsets `0`, `1`, `2`, `3`, and `4` modulo `n` for `5 ≤ n`.
-/

namespace CircuitSwitch.Circulant

open Finset

variable {n : ℕ} [NeZero n]

def site {d : ℕ} (z : (Fin n × Fin d) × Bool) : Bool × Fin n :=
  (z.2, if z.2 then z.1.1 + (z.1.2.val : Fin n) else z.1.1)

def layer (n : ℕ) (k : Fin 5) : Finset (Fin n × Fin 5) :=
  univ.filter fun e => e.2 = k

theorem simple {d : ℕ} (hn : d ≤ n) : Simple (site (n := n) (d := d)) := by
  rintro ⟨⟨i,k⟩,b⟩ ⟨⟨j,l⟩,c⟩ h
  have hbc : b = c := congrArg (fun x => x.1.1) h
  subst hbc
  have ⟨rfl, hs⟩ : i = j ∧ i + (k.val : Fin n) = j + (l.val : Fin n) := by
    cases b <;> simp [site] at h
    · exact h
    · exact h.symm
  have hkl : (k.val : Fin n) = (l.val : Fin n) := add_left_cancel hs
  have hval : k.val = l.val := by
    have hv := congrArg Fin.val hkl
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt hn),
      Nat.mod_eq_of_lt (lt_of_lt_of_le l.isLt hn)] using hv
  cases Fin.ext hval
  rfl

theorem perfect (k : Fin 5) : Perfect (site (n := n)) (layer n k) := by
  rintro ⟨b,i⟩
  refine ⟨((if b then i - (k.val : Fin n) else i, k), b), ?_, ?_⟩
  · cases b <;> simp [site, layer]
  · rintro ⟨⟨j,l⟩,c⟩ ⟨hs, hl⟩
    simp only [layer, mem_filter, mem_univ, true_and] at hl
    subst hl
    cases b <;> cases c <;> simp [site] at hs
    · subst hs; rfl
    · simp [eq_sub_of_add_eq hs]

theorem order {d : ℕ} (o : Bool × Fin n → Equiv.Perm (Fin d)) :
    ∃ p : ((Fin n × Fin d) × Bool) ≃ ((Bool × Fin n) × Fin d), ∀ z, p z = (site z,o (site z) z.1.2) := by
  refine ⟨{
    toFun := fun z => (site z, o (site z) z.1.2)
    invFun := fun ⟨s, m⟩ =>
      let k := (o s).symm m
      ((if s.1 then s.2 - (k.val : Fin n) else s.2, k), s.1)
    left_inv := ?_
    right_inv := ?_
  }, fun _ => rfl⟩
  · rintro ⟨⟨i,k⟩,b⟩
    cases b <;> simp [site]
  · rintro ⟨⟨b,i⟩,m⟩
    cases b <;> simp [site]

/-- Remove shift zero, one or four. Three consecutive shifts remain. -/
theorem three (hn : 5 ≤ n) : ThreeMatchings (site (n := n) (d := 5)) := by
  let k : Fin 3 → Fin 5 := ![0,1,4]
  have hk : ∀ i j, k i = k j → i = j := by unfold k; decide
  refine ⟨simple hn,fun i => layer n (k i),fun i => perfect _,?_,?_⟩
  · intro i
    let a : ℕ := if i = 2 then 0 else 2
    apply ring_three_connected hn (a : Fin n)
    intro u l
    have ha : a + l.val < 5 := by unfold a; split <;> omega
    let m : Fin 5 := ⟨a + l.val,ha⟩
    refine ⟨(u,m),?_,rfl,?_⟩
    · simp only [layer,mem_filter,mem_univ,true_and]
      have hneq : ∀ i l : Fin 3, (if i = 2 then 0 else 2) + l.val ≠ (k i).val := by
        unfold k
        decide
      exact fun h => hneq i l (congrArg Fin.val h)
    · simp [site,m,Nat.cast_add,add_assoc]
  · intro i j hij
    rw [disjoint_left]
    intro e hi hj
    exact hij (hk i j (((mem_filter.mp hi).2).symm.trans (mem_filter.mp hj).2))

open RailBridge RailBridge.Subdivision RailMixture FractionalCuts TourCertificate

/-- The order can be different at each of the `2n` pentagons. -/
theorem expansion {W : Type} [Fintype W] [DecidableEq W]
    (hn : 5 ≤ n) (o : Bool × Fin n → Equiv.Perm (Fin 5))
    (r : W) (L : Fin n × Fin 5 → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W) :
    ∃ C : Equiv.Perm ((Fin n × Fin 5) × Bool),
      (∀ z, site (C z) = site z ∧
        o (site (C z)) (C z).1.2 = o (site z) z.1.2 + 1) ∧
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  obtain ⟨p,hp⟩ := order o
  let u : Equiv.Perm ((Bool × Fin n) × Fin 5) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  let C := (p.trans u).trans p.symm
  have hc (z) : p (C z) = ((p z).1,(p z).2 + 1) := by
    change p (p.symm (u (p z))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨C,fun z => ?_,(three hn).expansion p (fun z => by rw [hp]) C hc
    r L hall hdisj hcover hL hcard⟩
  simpa only [hp,Prod.mk.injEq] using hc z

#print axioms expansion
#print axioms three
#print axioms simple
#print axioms perfect
#print axioms order

end CircuitSwitch.Circulant
