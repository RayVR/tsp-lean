import PathSubtour
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Alternating cap edges

An even set on each permutation cycle is the boundary of a set of edges.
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

theorem sum_symmDiff (P Q : Finset I) (g : I → ZMod 2) :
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

theorem path_boundary (A : Equiv.Perm I) {u v : I}
    (huv : u ≠ v) (hcycle : A.SameCycle u v) :
    ∃ Q : Finset I, ∀ f : I → ZMod 2,
      (∑ i ∈ Q, (f i + f (A i))) = f u + f v := by
  have hu : A u ≠ u := by
    intro hu
    exact huv (hcycle.eq_of_left hu)
  let O := (A.cycleOf u).support
  have hA : A.IsCycleOn O := A.isCycleOn_support_cycleOf u
  have huO : u ∈ O := by
    change u ∈ (A.cycleOf u).support
    rw [Equiv.Perm.mem_support_cycleOf_iff]
    exact ⟨Equiv.Perm.SameCycle.rfl, Equiv.Perm.mem_support.mpr hu⟩
  have hvO : v ∈ O := by
    change v ∈ (A.cycleOf u).support
    rw [Equiv.Perm.mem_support_cycleOf_iff]
    exact ⟨hcycle, Equiv.Perm.mem_support.mpr hu⟩
  obtain ⟨n, hncard, hn⟩ := hA.exists_pow_eq huO hvO
  let q : ℕ → I := fun k => (A ^ k) u
  let Q := (range n).image q
  have hqinj : ∀ a ∈ range n, ∀ b ∈ range n, q a = q b → a = b := by
    intro a ha b hb hab
    apply Nat.ModEq.eq_of_lt_of_lt ((hA.pow_apply_eq_pow_apply huO).mp hab)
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

def orbit (A : Equiv.Perm I) (i : I) : Finset I :=
  univ.filter fun j => A.SameCycle i j

theorem orbit_eq_of_sameCycle (A : Equiv.Perm I) {i j : I}
    (hij : A.SameCycle i j) : orbit A i = orbit A j := by
  ext x
  simp only [orbit, mem_filter, mem_univ, true_and]
  exact ⟨fun h => hij.symm.trans h, fun h => hij.trans h⟩

private theorem exists_boundary (A : Equiv.Perm I) :
    ∀ T : Finset I, (∀ i, Even ((orbit A i ∩ T).card)) →
      ∃ P : Finset I, ∀ f : I → ZMod 2,
        (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i := by
  intro T he
  refine Finset.strongInductionOn T (p := fun S =>
    (∀ i, Even ((orbit A i ∩ S).card)) →
      ∃ P : Finset I, ∀ f : I → ZMod 2,
        (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ S, f i) ?_ he
  intro S ih heS
  by_cases hS : S = ∅
  · subst S
    exact ⟨∅, by simp⟩
  · obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hS
    have huOrbit : u ∈ orbit A u := by simp [orbit, Equiv.Perm.SameCycle.rfl]
    have huInter : u ∈ orbit A u ∩ S := mem_inter.mpr ⟨huOrbit, hu⟩
    have hcardPos : 0 < (orbit A u ∩ S).card := card_pos.mpr ⟨u, huInter⟩
    obtain ⟨k, hk⟩ := heS u
    have hcardTwo : 2 ≤ (orbit A u ∩ S).card := by omega
    have hSTwo : 2 ≤ S.card := hcardTwo.trans (card_le_card inter_subset_right)
    obtain ⟨v, hvInter, huv⟩ :=
      exists_ne_of_one_lt_card (s := orbit A u ∩ S) (by omega) u
    have hv : v ∈ S := (mem_inter.mp hvInter).2
    have huvCycle : A.SameCycle u v := by
      simpa [orbit] using (mem_inter.mp hvInter).1
    let S' := (S.erase u).erase v
    have hvErase : v ∈ S.erase u := by simp [hv, huv]
    have hScard : S'.card = S.card - 2 := by
      rw [show S' = (S.erase u).erase v from rfl,
        card_erase_of_mem hvErase, card_erase_of_mem hu]
      omega
    have hSsub : S' ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨(erase_subset v (S.erase u)).trans (erase_subset u S), ?_⟩
      intro heq
      have := congrArg Finset.card heq
      omega
    have heS' : ∀ i, Even ((orbit A i ∩ S').card) := by
      intro i
      by_cases hiu : A.SameCycle i u
      · have hOrbit : orbit A i = orbit A u := orbit_eq_of_sameCycle A hiu
        rw [hOrbit]
        have huO : u ∈ orbit A u := huOrbit
        have hvO : v ∈ orbit A u := by simpa [orbit] using huvCycle
        have hEq : orbit A u ∩ S' = ((orbit A u ∩ S).erase u).erase v := by
          ext x
          simp [S', and_assoc, and_left_comm, and_comm]
        rw [hEq, card_erase_of_mem (by simp [hvO, hv, huv]),
          card_erase_of_mem (by simp [huO, hu])]
        obtain ⟨k, hk⟩ := heS u
        use k - 1
        omega
      · have huNot : u ∉ orbit A i := by simpa [orbit] using hiu
        have hvNot : v ∉ orbit A i := by
          simp only [orbit, mem_filter, mem_univ, true_and, not_true_eq_false]
          intro hiv
          exact hiu (hiv.trans huvCycle.symm)
        have hEq : orbit A i ∩ S' = orbit A i ∩ S := by
          ext x
          simp only [S', mem_inter, mem_erase]
          constructor
          · exact fun h => ⟨h.1, h.2.2.2⟩
          · intro h
            have hxv : x ≠ v := by
              intro hx
              subst x
              exact hvNot h.1
            have hxu : x ≠ u := by
              intro hx
              subst x
              exact huNot h.1
            exact ⟨h.1, hxv, hxu, h.2⟩
        rw [hEq]
        exact heS i
    obtain ⟨P, hP⟩ := ih S' hSsub heS'
    obtain ⟨Q, hQ⟩ := path_boundary A huv.symm huvCycle
    refine ⟨symmDiff P Q, fun f => ?_⟩
    rw [sum_symmDiff, hP f, hQ f]
    have hSsum : (∑ i ∈ S, f i) = f u + f v + ∑ i ∈ S', f i := by
      rw [← sum_erase_add _ _ hu, ← sum_erase_add _ _ hvErase]
      change (∑ i ∈ S', f i) + f v + f u = f u + f v + ∑ i ∈ S', f i
      ac_rfl
    rw [hSsum]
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

/-- An even set on each cycle has a boundary representation and its complement. -/
theorem perm_boundary (A : Equiv.Perm I) (T : Finset I)
    (he : ∀ i, Even (((univ.filter fun j => A.SameCycle i j) ∩ T).card)) :
    ∃ P : Finset I, ∀ f : I → ZMod 2,
      ((∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i) ∧
      ((∑ i ∈ Pᶜ, (f i + f (A i))) = ∑ i ∈ T, f i) := by
  obtain ⟨P, hP⟩ := exists_boundary A T (by simpa [orbit] using he)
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

/-- A single cycle needs only the parity of the full set. -/
theorem cap_alternation_compl (A : Equiv.Perm I)
    (hcycle : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (T : Finset I) (hT : Even T.card) :
    ∃ P : Finset I, ∀ f : I → ZMod 2,
      ((∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i) ∧
      ((∑ i ∈ Pᶜ, (f i + f (A i))) = ∑ i ∈ T, f i) := by
  apply perm_boundary
  intro i
  have h : ∀ j, A.SameCycle i j :=
    fun j => (cycle_on_univ A hcycle).2 (mem_univ i) (mem_univ j)
  simpa [h] using hT

#print axioms perm_boundary
#print axioms cap_alternation_compl
#print axioms constant_of_cycle_eq_off
#print axioms boundary_card_le_twice
#print axioms boundary_nearly_balanced

end
end RailBridge
