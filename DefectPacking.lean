import LocalObstructions
import FindDefect
import QuartetSolver

namespace TourDecomposition.DefectPacking

open Finset
open TourDecomposition.FindDefect

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Select a maximal disjoint subfamily from a list. -/
def packList : List (Finset V) → Finset (Finset V)
  | [] => ∅
  | Q :: qs =>
      let P := packList qs
      if ∀ R ∈ P, Disjoint Q R then insert Q P else P

/-- Select a canonical maximal disjoint subfamily. -/
def packing (F : Finset (Finset V)) : Finset (Finset V) :=
  packList (F.sort FindDefect.setLE)

/-- The union of the selected constraints is a feasible deletion set. -/
def packingUnion (F : Finset (Finset V)) : Finset V :=
  (packing F).biUnion id

/-- Select the minimum vertex of a nonempty constraint. -/
def representative (Q : Finset V) : Finset V :=
  if hQ : Q.Nonempty then {Q.min' hQ} else ∅

/-- Select one canonical vertex from each packed constraint. -/
def packingRepresentatives (F : Finset (Finset V)) : Finset V :=
  (packing F).biUnion representative

omit [Fintype V] in
theorem representative_subset (Q : Finset V) : representative Q ⊆ Q := by
  intro v hv
  unfold representative at hv
  split at hv
  · rename_i hQ
    rw [mem_singleton] at hv
    exact hv ▸ Q.min'_mem hQ
  · simp at hv

private theorem packList_subset {qs : List (Finset V)} :
    ∀ Q ∈ packList qs, Q ∈ qs := by
  induction qs with
  | nil =>
      intro Q hQ
      simp [packList] at hQ
  | cons A qs ih =>
      intro Q hQ
      simp only [packList] at hQ
      split at hQ
      · exact (mem_insert.mp hQ).elim (fun h => h ▸ List.mem_cons_self) fun h =>
          List.mem_cons_of_mem A (ih Q h)
      · exact List.mem_cons_of_mem A (ih Q hQ)

private theorem packList_pairwise (qs : List (Finset V)) :
    ((packList qs : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
  induction qs with
  | nil => simp [packList]
  | cons Q qs ih =>
      simp only [packList]
      split
      · rename_i hQ
        simpa only [Finset.coe_insert] using
          (Set.pairwiseDisjoint_insert.mpr ⟨ih,fun R hR _ => hQ R hR⟩)
      · exact ih

private theorem packList_maximal (qs : List (Finset V))
    (hne : ∀ Q ∈ qs, Q.Nonempty) :
    ∀ Q ∈ qs, ∃ R ∈ packList qs, ¬ Disjoint Q R := by
  induction qs with
  | nil => simp
  | cons A qs ih =>
      intro Q hQ
      have hneTail : ∀ R ∈ qs, R.Nonempty := fun R hR => hne R (List.mem_cons_of_mem A hR)
      simp only [packList]
      split
      · rename_i hdisj
        rcases List.mem_cons.mp hQ with hQA | hQ
        · subst Q
          refine ⟨A,mem_insert_self _ _,?_⟩
          obtain ⟨v,hv⟩ := hne A List.mem_cons_self
          exact not_disjoint_iff.mpr ⟨v,hv,hv⟩
        · obtain ⟨R,hRP,hQR⟩ := ih hneTail Q hQ
          exact ⟨R,mem_insert_of_mem hRP,hQR⟩
      · rename_i hnot
        push_neg at hnot
        rcases List.mem_cons.mp hQ with hQA | hQ
        · subst Q
          exact hnot
        · exact ih hneTail Q hQ

theorem packing_subset (F : Finset (Finset V)) : packing F ⊆ F := by
  intro Q hQ
  apply (mem_sort FindDefect.setLE).mp
  exact packList_subset Q hQ

theorem packing_pairwise (F : Finset (Finset V)) :
    ((packing F : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id :=
  packList_pairwise _

theorem packingRepresentatives_pairwise (F : Finset (Finset V)) :
    ((packing F : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint representative :=
  (packing_pairwise F).mono_on fun _ _ => representative_subset _

theorem packing_maximal {F : Finset (Finset V)}
    (hne : ∀ Q ∈ F, Q.Nonempty) {Q : Finset V} (hQ : Q ∈ F) :
    ∃ R ∈ packing F, ¬ Disjoint Q R := by
  apply packList_maximal _ (fun R hR => hne R ((mem_sort FindDefect.setLE).mp hR)) Q
  exact (mem_sort FindDefect.setLE).mpr hQ

theorem packingUnion_hits {F : Finset (Finset V)}
    (hne : ∀ Q ∈ F, Q.Nonempty) : Hits (packingUnion F) F := by
  intro Q hQ
  obtain ⟨R,hRP,hQR⟩ := packing_maximal hne hQ
  obtain ⟨v,hvQ,hvR⟩ := not_disjoint_iff.mp hQR
  exact ⟨v,hvQ,mem_biUnion.mpr ⟨R,hRP,hvR⟩⟩

omit [LinearOrder V] [Fintype V] in
theorem pairwise_card_le_of_hits {F : Finset (Finset V)} {D : Finset V}
    (hpair : ((F : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id)
    (hhit : Hits D F) : F.card ≤ D.card := by
  let chooseHit : ∀ Q : ↥F, {v // v ∈ D} := fun Q =>
    ⟨(hhit Q Q.property).choose,(hhit Q Q.property).choose_spec.2⟩
  have hinj : Function.Injective chooseHit := by
    intro Q R heq
    apply Subtype.ext
    by_contra hQR
    have hdisj := hpair Q.property R.property hQR
    have hvQ := (hhit Q Q.property).choose_spec.1
    have hvR := (hhit R R.property).choose_spec.1
    have hvEq : (chooseHit Q).val = (chooseHit R).val := congrArg Subtype.val heq
    have hvR' : (chooseHit Q).val ∈ R.val := by
      rw [hvEq]
      exact hvR
    exact Finset.disjoint_left.mp hdisj hvQ hvR'
  simpa using Fintype.card_le_of_injective chooseHit hinj

theorem packing_card_le_of_hits {F : Finset (Finset V)} {D : Finset V}
    (hhit : Hits D F) : (packing F).card ≤ D.card :=
  pairwise_card_le_of_hits (packing_pairwise F) fun Q hQ => hhit Q (packing_subset F hQ)

theorem packingUnion_card_le {F : Finset (Finset V)} {w : ℕ}
    (hwidth : ∀ Q ∈ F, Q.card ≤ w) :
    (packingUnion F).card ≤ w * (packing F).card := by
  unfold packingUnion
  calc
    ((packing F).biUnion id).card ≤ (packing F).card * w :=
      card_biUnion_le_card_mul _ _ _ fun Q hQ => hwidth Q (packing_subset F hQ)
    _ = w * (packing F).card := Nat.mul_comm _ _

theorem packingRepresentatives_card {F : Finset (Finset V)}
    (hne : ∀ Q ∈ F, Q.Nonempty) :
    (packingRepresentatives F).card = (packing F).card := by
  unfold packingRepresentatives
  rw [card_biUnion (packingRepresentatives_pairwise F)]
  rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro Q hQ
  simp [representative,hne Q (packing_subset F hQ)]

theorem packingRepresentatives_hits_of_pairwise {F : Finset (Finset V)}
    (hne : ∀ Q ∈ F, Q.Nonempty)
    (hpair : ((F : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) :
    Hits (packingRepresentatives F) F := by
  intro Q hQ
  have hQP : Q ∈ packing F := by
    by_contra hnot
    obtain ⟨R,hRP,hQR⟩ := packing_maximal hne hQ
    have hRF := packing_subset F hRP
    have hneQR : Q ≠ R := fun he => hnot (he ▸ hRP)
    exact hQR (hpair hQ hRF hneQR)
  have hQne := hne Q hQ
  refine ⟨Q.min' hQne,Q.min'_mem hQne,?_⟩
  apply mem_biUnion.mpr
  refine ⟨Q,hQP,?_⟩
  simp [representative,hQne]

theorem packingRepresentatives_minimum_of_pairwise {F : Finset (Finset V)}
    (hne : ∀ Q ∈ F, Q.Nonempty)
    (hpair : ((F : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) :
    Hits (packingRepresentatives F) F ∧
      ∀ D : Finset V, Hits D F → (packingRepresentatives F).card ≤ D.card := by
  refine ⟨packingRepresentatives_hits_of_pairwise hne hpair,fun D hD => ?_⟩
  rw [packingRepresentatives_card hne]
  exact packing_card_le_of_hits hD

instance hitsDecidable (D : Finset V) (F : Finset (Finset V)) : Decidable (Hits D F) := by
  unfold Hits
  infer_instance

/-- Check feasibility and equality with the packing lower bound. -/
def certifiesMinimum (F : Finset (Finset V)) (D : Finset V) : Bool :=
  decide (Hits D F ∧ D.card = (packing F).card)

theorem certifiesMinimum_sound {F : Finset (Finset V)} {D : Finset V}
    (h : certifiesMinimum F D = true) :
    Hits D F ∧ ∀ E : Finset V, Hits E F → D.card ≤ E.card := by
  have hs : Hits D F ∧ D.card = (packing F).card := of_decide_eq_true h
  refine ⟨hs.1,fun E hE => ?_⟩
  rw [hs.2]
  exact packing_card_le_of_hits hE

/-- Compare the canonical representatives with all constraints and the packing lower bound. -/
def packingMinimum? (F : Finset (Finset V)) : Option (Finset V) :=
  let D := packingRepresentatives F
  if certifiesMinimum F D then some D else none

theorem packingMinimum?_sound {F : Finset (Finset V)} {D : Finset V}
    (h : packingMinimum? F = some D) :
    Hits D F ∧ ∀ E : Finset V, Hits E F → D.card ≤ E.card := by
  dsimp [packingMinimum?] at h
  split at h
  · rename_i hcert
    obtain rfl := Option.some.inj h
    exact certifiesMinimum_sound hcert
  · contradiction

theorem packingMinimum?_returns_of_pairwise {F : Finset (Finset V)}
    (hne : ∀ Q ∈ F, Q.Nonempty)
    (hpair : ((F : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) :
    packingMinimum? F = some (packingRepresentatives F) := by
  have hcert : certifiesMinimum F (packingRepresentatives F) = true := by
    apply decide_eq_true
    exact ⟨packingRepresentatives_hits_of_pairwise hne hpair,
      packingRepresentatives_card hne⟩
  simp [packingMinimum?,hcert]

theorem packingMinimum?_singleton {Q : Finset V} (hQ : Q.Nonempty) :
    packingMinimum? {Q} = some {Q.min' hQ} := by
  rw [packingMinimum?_returns_of_pairwise (by simpa) (by simp)]
  congr 1
  simp [packingRepresentatives,packing,packList,representative,hQ]

/-- A single obstruction with multiple vertices produces a minimum singleton deletion. -/
theorem packingMinimum?_single_obstruction {Q : Finset V} (hQ : 1 < Q.card) :
    packingMinimum? {Q} = some {Q.min' (card_pos.mp (by omega))} := by
  apply packingMinimum?_singleton

section BadSets

open TourDecomposition.LocalObstructions

theorem badSets_packing_bounds {good : Finset V → Prop} [DecidablePred good] :
    let F := badSets good
    Hits (packingUnion F) F ∧
      (packingUnion F).card ≤ 5 * (packing F).card ∧
      ∀ D : Finset V, Hits D F → (packing F).card ≤ D.card := by
  exact ⟨packingUnion_hits fun _ hA => badSets_nonempty hA,
    packingUnion_card_le fun _ hA => badSets_card_le_five hA,
    fun _ => packing_card_le_of_hits⟩

theorem quartet_exception_bounds (q : V → V → ℚ) :
    (packing (badSets (Quartet.Good q))).card ≤ (Quartet.exceptions q).card ∧
      (Quartet.exceptions q).card ≤
        (packingUnion (badSets (Quartet.Good q))).card := by
  obtain ⟨hgood,hmin⟩ := Quartet.exceptions_spec q
  have hexc : Hits (Quartet.exceptions q) (badSets (Quartet.Good q)) :=
    (hits_badSets_iff (Quartet.good_empty q) (Quartet.good_local q) _).mpr hgood
  exact ⟨packing_card_le_of_hits hexc,
    hmin _ ((hits_badSets_iff (Quartet.good_empty q) (Quartet.good_local q) _).mp
      (packingUnion_hits fun _ hA => badSets_nonempty hA))⟩

/-- Use the packing certificate before the exact exception search. -/
def quartetPackingExceptions? (q : V → V → ℚ) : Option (Finset V) :=
  packingMinimum? (badSets (Quartet.Good q))

theorem quartetPackingExceptions_sound (q : V → V → ℚ) {D : Finset V}
    (h : quartetPackingExceptions? q = some D) :
    Quartet.Good q Dᶜ ∧
      ∀ E : Finset V, Quartet.Good q Eᶜ → D.card ≤ E.card := by
  have hs := packingMinimum?_sound h
  refine ⟨(hits_badSets_iff (Quartet.good_empty q) (Quartet.good_local q) _).mp hs.1,
    fun E hE => ?_⟩
  exact hs.2 E ((hits_badSets_iff (Quartet.good_empty q) (Quartet.good_local q) _).mpr hE)

end BadSets

section Violations

theorem violation_packing_bounds (cuts : Finset (Finset V)) (q : V → V → ℚ) :
    let F := FindDefect.violations cuts q
    Hits (packingUnion F) F ∧
      (packingUnion F).card ≤ 4 * (packing F).card ∧
      ∀ D : Finset V, Hits D F → (packing F).card ≤ D.card := by
  exact ⟨packingUnion_hits fun _ hA => FindDefect.violations_nonempty hA,
    packingUnion_card_le fun _ hA => FindDefect.violations_card_le_four hA,
    fun _ => packing_card_le_of_hits⟩

end Violations

#print axioms packingUnion_hits
#print axioms packing_card_le_of_hits
#print axioms packingUnion_card_le
#print axioms packingRepresentatives_minimum_of_pairwise
#print axioms certifiesMinimum_sound
#print axioms packingMinimum?_sound
#print axioms packingMinimum?_single_obstruction
#print axioms badSets_packing_bounds
#print axioms quartet_exception_bounds
#print axioms quartetPackingExceptions_sound
#print axioms violation_packing_bounds

end TourDecomposition.DefectPacking
