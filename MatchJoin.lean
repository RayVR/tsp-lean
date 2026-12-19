import MatchSwitch

/-!
# Two connected matching circles

An internal matching can minimize the number of colorings that also respect
the external matching. A switch across a split fiber strictly reduces this
number. The minimum thus has one global component.
-/

namespace FundamentalMatch

open Finset

noncomputable section

variable {W V : Type} [Fintype W] [DecidableEq W]

private def invariantColors (M L : W → W) : Finset (W → Bool) := by
  classical
  exact univ.filter fun b ↦ Invariant M b ∧ Invariant L b

private def admissible (pi : W → V) (H : W → W) : Finset (W → W) := by
  classical
  exact univ.filter fun M ↦ IsMatching M ∧ Internal pi M ∧ FiberConnected pi M H

omit [Fintype W] [DecidableEq W] in
private theorem fiberConnected_comm {pi : W → V} {M H : W → W}
    (h : FiberConnected pi M H) : FiberConnected pi H M := by
  intro b hb hM
  exact h b hM hb

/-- One internal matching can connect all components of the external matching. -/
theorem exists_left_join
    (pi : W → V) (L M H : W → W)
    (hL : IsMatching L) (hM : IsMatching M) (hH : IsMatching H)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hMH : FiberConnected pi M H)
    (hbase : ∀ b : W → Bool,
      FiberConstant pi b → Invariant L b → GloballyConstant b) :
    ∃ N : W → W,
      IsMatching N ∧ Internal pi N ∧ FiberConnected pi N H ∧
      ∀ b : W → Bool, Invariant N b → Invariant L b → GloballyConstant b := by
  classical
  let A := admissible pi H
  have hA : A.Nonempty := by
    refine ⟨M, ?_⟩
    simp [A, admissible, hM, hMi, hMH]
  obtain ⟨N, hN, hmin⟩ := exists_min_image A
    (fun K ↦ (invariantColors K L).card) hA
  have hN' : IsMatching N ∧ Internal pi N ∧ FiberConnected pi N H := by
    simpa [A, admissible] using hN
  obtain ⟨hNmatch, hNint, hNfiber⟩ := hN'
  refine ⟨N, hNmatch, hNint, hNfiber, ?_⟩
  intro b hNb hLb
  by_contra hb
  have hnotFiber : ¬ FiberConstant pi b := fun hfiber ↦ hb (hbase b hfiber hLb)
  have hnotH : ¬ Invariant H b := fun hHb ↦ hnotFiber (hNfiber b hNb hHb)
  rw [Invariant] at hnotH
  push_neg at hnotH
  obtain ⟨u, hu⟩ := hnotH
  obtain ⟨K, hKmatch, hKint, hKfiber, hmono, hexclude⟩ :=
    exists_improving_switch hNmatch hH hL hNint hHi hNfiber b hNb hLb u hu
  have hK : K ∈ A := by simp [A, admissible, hKmatch, hKint, hKfiber]
  have hsub : invariantColors K L ⊂ invariantColors N L := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨_, hKc, hLc⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨mem_univ _, hmono c hKc hLc, hLc⟩
    · intro heq
      have hbOld : b ∈ invariantColors N L := mem_filter.mpr ⟨mem_univ _, hNb, hLb⟩
      have hbNew : b ∈ invariantColors K L := heq.symm ▸ hbOld
      exact hexclude (mem_filter.mp hbNew).2.1
  exact (not_lt_of_ge (hmin K hK)) (card_lt_card hsub)

/-- Each internal matching can complete the external matching to a cycle.
The first new matching connects each fiber with the initial second matching and with its replacement. -/
theorem exists_two_joins
    (pi : W → V) (L M H : W → W)
    (hL : IsMatching L) (hM : IsMatching M) (hH : IsMatching H)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hMH : FiberConnected pi M H)
    (hbase : ∀ b : W → Bool,
      FiberConstant pi b → Invariant L b → GloballyConstant b) :
    ∃ N K : W → W,
      IsMatching N ∧ IsMatching K ∧
      Internal pi N ∧ Internal pi K ∧ FiberConnected pi N K ∧ FiberConnected pi N H ∧
      (∀ b : W → Bool, Invariant N b → Invariant L b → GloballyConstant b) ∧
      ∀ b : W → Bool, Invariant K b → Invariant L b → GloballyConstant b := by
  obtain ⟨N, hNmatch, hNint, hNH, hNL⟩ :=
    exists_left_join pi L M H hL hM hH hMi hHi hMH hbase
  obtain ⟨K, hKmatch, hKint, hKN, hKL⟩ :=
    exists_left_join pi L H N hL hH hNmatch hHi hNint
      (fiberConnected_comm hNH) hbase
  exact ⟨N, K, hNmatch, hKmatch, hNint, hKint,
    fiberConnected_comm hKN, hNH, hNL, hKL⟩

#print axioms exists_left_join
#print axioms exists_two_joins

end
end FundamentalMatch
