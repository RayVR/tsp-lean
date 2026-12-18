import PathSubtour
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Alternating cap edges

An even set of cap vertices is the boundary of a set of edges on one cycle.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem cycle_on_univ (A : Equiv.Perm I)
    (hcycle : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false) :
    A.IsCycleOn (Finset.univ : Finset I) := by
  refine ⟨A.bijOn (by simp), ?_⟩
  intro x _ y _
  let R : Finset I := univ.filter fun z => A.SameCycle x z
  have hxR : x ∈ R := by
    simp [R, Equiv.Perm.SameCycle.rfl]
  have hclosed : ∀ z ∈ R, A z ∈ R := by
    intro z hz
    simp only [R, mem_filter, mem_univ, true_and] at hz ⊢
    exact hz.apply_right
  have hyR : y ∈ R := by
    by_contra hy
    let g : I → Bool := fun z => decide (z ∈ R)
    have hg : PathSubtour.Nonconstant g := ⟨x, y, by simp [g, hxR, hy]⟩
    obtain ⟨z, hz, hAz⟩ := hcycle g hg
    have hzR : z ∈ R := by simpa [g] using hz
    have hAzR : A z ∉ R := by simpa [g] using hAz
    exact hAzR (hclosed z hzR)
  simpa [R] using hyR

private theorem two_eq_zero : (2 : ZMod 2) = 0 := ZMod.natCast_self 2

private theorem add_self_zero (a : ZMod 2) : a + a = 0 := by
  calc
    a + a = 2 * a := by ring
    _ = 0 := by rw [two_eq_zero, zero_mul]

private theorem sum_symmDiff (P Q : Finset I) (g : I → ZMod 2) :
    ∑ i ∈ symmDiff P Q, g i = (∑ i ∈ P, g i) + ∑ i ∈ Q, g i := by
  have hmem (S : Finset I) :
      ∑ i ∈ S, g i = ∑ i, if i ∈ S then g i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [hmem, hmem, hmem]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hiP : i ∈ P <;> by_cases hiQ : i ∈ Q
  · simp [Finset.mem_symmDiff, hiP, hiQ, add_self_zero]
  · simp [Finset.mem_symmDiff, hiP, hiQ]
  · simp [Finset.mem_symmDiff, hiP, hiQ]
  · simp [Finset.mem_symmDiff, hiP, hiQ]

private theorem path_boundary (A : Equiv.Perm I)
    (hA : A.IsCycleOn (Finset.univ : Finset I)) (u v : I) :
    ∃ Q : Finset I, ∀ f : I → ZMod 2,
      (∑ i ∈ Q, (f i + f (A i))) = f u + f v := by
  obtain ⟨n, hncard, hn⟩ := hA.exists_pow_eq (mem_univ u) (mem_univ v)
  let q : ℕ → I := fun k => (A ^ k) u
  let Q := (range n).image q
  have hqinj : ∀ a ∈ range n, ∀ b ∈ range n, q a = q b → a = b := by
    intro a ha b hb hab
    apply Nat.ModEq.eq_of_lt_of_lt ((hA.pow_apply_eq_pow_apply (mem_univ u)).mp hab)
    · exact (mem_range.mp ha).trans hncard
    · exact (mem_range.mp hb).trans hncard
  refine ⟨Q, fun f => ?_⟩
  rw [sum_image hqinj]
  have hstep (k : ℕ) : f (A (q k)) = f (q (k + 1)) := by
    simp [q, pow_succ']
  simp_rw [hstep]
  have htel : ∀ m : ℕ, (∑ k ∈ range m, (f (q k) + f (q (k + 1)))) =
      f (q 0) + f (q m) := by
    intro m
    induction m with
    | zero => simpa using (add_self_zero (f (q 0))).symm
    | succ m ih =>
        rw [sum_range_succ, ih]
        calc
          f (q 0) + f (q m) + (f (q m) + f (q (m + 1))) =
              f (q 0) + f (q (m + 1)) + (f (q m) + f (q m)) := by ac_rfl
          _ = f (q 0) + f (q (m + 1)) := by rw [add_self_zero, add_zero]
  rw [htel]
  change f u + f ((A ^ n) u) = f u + f v
  rw [hn]

private theorem exists_boundary (A : Equiv.Perm I)
    (hA : A.IsCycleOn (Finset.univ : Finset I)) :
    ∀ T : Finset I, Even T.card →
      ∃ P : Finset I, ∀ f : I → ZMod 2,
        (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i := by
  intro T hEven
  refine Finset.strongInductionOn T (p := fun S => Even S.card →
    ∃ P : Finset I, ∀ f : I → ZMod 2,
      (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ S, f i) ?_ hEven
  intro T ih hEven
  by_cases hT : T = ∅
  · subst T
    exact ⟨∅, by simp⟩
  · obtain ⟨k, hk⟩ := hEven
    have hkpos : 0 < k := by
      by_contra hk0
      have : T.card = 0 := by omega
      exact hT (card_eq_zero.mp this)
    have hcard : 1 < T.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hcard
    let T' := (T.erase u).erase v
    have hvErase : v ∈ T.erase u := by simp [hv, Ne.symm huv]
    have hTcard : T'.card = T.card - 2 := by
      rw [show T' = (T.erase u).erase v from rfl,
        card_erase_of_mem hvErase, card_erase_of_mem hu]
      omega
    have hTlt : T'.card < T.card := by omega
    have hTsub : T' ⊂ T := by
      rw [ssubset_iff_subset_ne]
      refine ⟨(Finset.erase_subset v (T.erase u)).trans (Finset.erase_subset u T), ?_⟩
      intro heq
      have := congrArg Finset.card heq
      omega
    have hTEven : Even T'.card := by
      use k - 1
      omega
    obtain ⟨P, hP⟩ := ih T' hTsub hTEven
    obtain ⟨Q, hQ⟩ := path_boundary A hA u v
    refine ⟨symmDiff P Q, fun f => ?_⟩
    rw [sum_symmDiff, hP f, hQ f]
    have hTsum : (∑ i ∈ T, f i) = f u + f v + ∑ i ∈ T', f i := by
      rw [← sum_erase_add _ _ hu, ← sum_erase_add _ _ hvErase]
      change (∑ i ∈ T', f i) + f v + f u = f u + f v + ∑ i ∈ T', f i
      ac_rfl
    rw [hTsum]
    ac_rfl

omit [Fintype I] [DecidableEq I] in
theorem constant_of_cycle_eq_off (A : Equiv.Perm I)
    (hcycle : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (i : I) (f : I → Bool) (hf : ∀ j, j ≠ i → f j = f (A j)) :
    ¬PathSubtour.Nonconstant f := by
  intro hn
  obtain ⟨j, hj, hAj⟩ := hcycle f hn
  have hji : j = i := by
    by_contra hne
    have := hf j hne
    simp_all
  have hnnot : PathSubtour.Nonconstant (fun j => !f j) := by
    obtain ⟨u, v, huv⟩ := hn
    exact ⟨u, v, fun h => huv (Bool.not_inj h)⟩
  obtain ⟨j, hj', hAj'⟩ := hcycle (fun j => !f j) hnnot
  have hji' : j = i := by
    by_contra hne
    have := hf j hne
    simp_all
  subst j
  simp_all

omit [Fintype I] in
theorem boundary_card_le_twice (A : Equiv.Perm I) (P T : Finset I)
    (hboundary : ∀ f : I → ZMod 2,
      (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i) :
    T.card ≤ 2 * P.card := by
  have hsub : T ⊆ P ∪ P.image A := by
    intro i hi
    by_contra hnot
    have hiP : i ∉ P := by
      intro hip
      exact hnot (mem_union_left _ hip)
    have hiA : i ∉ P.image A := by
      intro hip
      exact hnot (mem_union_right _ hip)
    let f : I → ZMod 2 := fun j => if j = i then 1 else 0
    have hb := hboundary f
    have hleft : (∑ j ∈ P, (f j + f (A j))) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hji : j ≠ i := fun h => hiP (h ▸ hj)
      have hAji : A j ≠ i := by
        intro h
        exact hiA (mem_image.mpr ⟨j, hj, h⟩)
      simp [f, hji, hAji]
    have hright : (∑ j ∈ T, f j) = 1 := by
      rw [← sum_erase_add _ _ hi]
      simp [f]
    rw [hleft, hright] at hb
    exact zero_ne_one hb
  calc
    T.card ≤ (P ∪ P.image A).card := card_le_card hsub
    _ ≤ P.card + (P.image A).card := card_union_le _ _
    _ = 2 * P.card := by rw [card_image_of_injective P A.injective]; omega

/-- If the boundary misses at most one vertex, the two sizes differ by at most one. -/
theorem boundary_nearly_balanced (A : Equiv.Perm I) (P T : Finset I)
    (hmiss : Fintype.card I ≤ T.card + 1)
    (hP : ∀ f : I → ZMod 2,
      (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i)
    (hPc : ∀ f : I → ZMod 2,
      (∑ i ∈ Pᶜ, (f i + f (A i))) = ∑ i ∈ T, f i) :
    P.card ≤ (Fintype.card I + 1) / 2 ∧
      Pᶜ.card ≤ (Fintype.card I + 1) / 2 := by
  have hPbound := boundary_card_le_twice A P T hP
  have hPcbound := boundary_card_le_twice A Pᶜ T hPc
  have htotal := card_add_card_compl P
  omega

/-- An even vertex set is the boundary of a cap-edge set on one cycle. -/
theorem cap_alternation (A : Equiv.Perm I)
    (hcycle : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (T : Finset I) (hT : Even T.card) :
    ∃ P : Finset I, ∀ f : I → ZMod 2,
      (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i := by
  exact exists_boundary A (cycle_on_univ A hcycle) T hT

/-- The complementary cap-edge set has the same boundary. -/
theorem cap_alternation_compl (A : Equiv.Perm I)
    (hcycle : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (T : Finset I) (hT : Even T.card) :
    ∃ P : Finset I, ∀ f : I → ZMod 2,
      ((∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i) ∧
      ((∑ i ∈ Pᶜ, (f i + f (A i))) = ∑ i ∈ T, f i) := by
  obtain ⟨P, hP⟩ := cap_alternation A hcycle T hT
  refine ⟨P, fun f => ⟨hP f, ?_⟩⟩
  let g : I → ZMod 2 := fun i => f i + f (A i)
  have htotal : ∑ i, g i = 0 := by
    have hperm : (∑ i, f (A i)) = ∑ i, f i := Equiv.sum_comp A f
    simp only [g, sum_add_distrib, hperm]
    rw [← two_mul, two_eq_zero, zero_mul]
  have hparts := sum_sdiff (s₁ := P) (s₂ := (univ : Finset I)) (subset_univ P)
      (f := g)
  have hparts' : (∑ i ∈ Pᶜ, g i) + ∑ i ∈ P, g i = ∑ i, g i := by
    simpa only [compl_eq_univ_sdiff] using hparts
  have hdouble : (∑ i ∈ P, g i) + ∑ i ∈ P, g i = 0 :=
    add_self_zero _
  calc
    ∑ i ∈ Pᶜ, g i =
        (∑ i ∈ Pᶜ, g i) + ((∑ i ∈ P, g i) + ∑ i ∈ P, g i) := by
          rw [hdouble, add_zero]
    _ = ((∑ i ∈ Pᶜ, g i) + ∑ i ∈ P, g i) + ∑ i ∈ P, g i := by
          ac_rfl
    _ = ∑ i ∈ P, g i := by rw [hparts', htotal, zero_add]
    _ = ∑ i ∈ T, f i := hP f

#print axioms cap_alternation
#print axioms cap_alternation_compl
#print axioms constant_of_cycle_eq_off
#print axioms boundary_card_le_twice
#print axioms boundary_nearly_balanced

end
end RailBridge
