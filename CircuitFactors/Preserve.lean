import CircuitFactors.Complete

/-!
# Keep specified circuit visits away from the chosen regions
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {P : Finset (Finset V)} {Q : Finset (Finset E)}

/-- A circuit visit that was split in the initial coloring stays split.
Two such visits at one vertex use complementary pairs. -/
theorem retain_switches (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (ha : ∀ A ∈ P, 4 ≤ A.card ∧ (border g A).card = 6 ∧
      ∀ v ∈ A, ∃ F : Finset E, Joins g F (A.erase v) ∧ Joins g (inside g A \ F) A)
    (hc : ∀ K ∈ Q, Circuit g K) (hq : (Q : Set (Finset E)).PairwiseDisjoint id)
    {X : Finset E} (hx : EvenState g X) :
    ∃ Z : Finset E, (∀ v, (Z ∩ star g v).card = 2) ∧
      (∀ A ∈ P, (Z ∩ border g A).Nonempty ∧ ((univ \ Z) ∩ border g A).Nonempty) ∧
      ∀ K ∈ Q, ∀ v ∈ vertices g K, (∀ A ∈ P, v ∉ A) →
        (X ∩ (K ∩ star g v)).card = 1 → (Z ∩ (K ∩ star g v)).card = 1 := by
  have hm (v : V) : ∃ M ⊆ star g v, 2 * (X ∩ M).card = M.card ∧
      ∀ Z : Finset E, (Z ∩ star g v).card = 2 → 2 * (Z ∩ M).card = M.card →
        ∀ K ∈ Q, v ∈ vertices g K → (X ∩ (K ∩ star g v)).card = 1 →
          (Z ∩ (K ∩ star g v)).card = 1 := by
    by_cases h : ∃ K ∈ Q, v ∈ vertices g K ∧ (X ∩ (K ∩ star g v)).card = 1
    · obtain ⟨K,hk,hv,hs⟩ := h
      have h₂ := (hc K hk).degree hl hv
      refine ⟨K ∩ star g v,inter_subset_right,by rw [hs,h₂],?_⟩
      intro Z hz hm J hj hw _
      have hsplit : (Z ∩ (K ∩ star g v)).card = 1 := by omega
      by_cases he : K = J
      · exact he ▸ hsplit
      exact other_pair inter_subset_right inter_subset_right
        ((hq hk hj he).mono inter_subset_left inter_subset_left)
        h₂ ((hc J hj).degree hl hw) (hg.degree v) hz hsplit
    exact ⟨∅,empty_subset _,by simp,fun _ _ _ K hk hv hs => (h ⟨K,hk,hv,hs⟩).elim⟩
  choose M hM hX hp using hm
  obtain ⟨Z,hz,hb,hf⟩ := split_two_trees hg hl hd ha hx M fun v => ⟨hM v,hX v⟩
  exact ⟨Z,hz,hb,fun K hk v hv hfree => hp v Z (hz v) (hf v hfree) K hk hv⟩

#print axioms retain_switches

/-- Split each selected cut and retain a split on each circuit outside the regions. -/
theorem cuts_and_circuits (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (ha : ∀ A ∈ P, 4 ≤ A.card ∧ (border g A).card = 6 ∧
      ∀ v ∈ A, ∃ F : Finset E, Joins g F (A.erase v) ∧ Joins g (inside g A \ F) A)
    (hc : ∀ K ∈ Q, Circuit g K) (hq : (Q : Set (Finset E)).PairwiseDisjoint id)
    (hf : ∀ K ∈ Q, ∀ A ∈ P, Disjoint (vertices g K) A) :
    ∃ Z : Finset E, (∀ v, (Z ∩ star g v).card = 2) ∧
      (∀ A ∈ P, (Z ∩ border g A).Nonempty ∧ ((univ \ Z) ∩ border g A).Nonempty) ∧
      ∀ K ∈ Q, ∃ v ∈ vertices g K, (Z ∩ (K ∩ star g v)).card = 1 := by
  obtain ⟨q,hp,R,he,_,ht,_⟩ := split_circuit_rows hg hl h6 hn hc hq
  let i : Fin (3 * q) := ⟨0,by omega⟩
  obtain ⟨Z,hz,hb,hs⟩ := retain_switches hg hl hd ha hc hq (he i)
  refine ⟨Z,hz,hb,?_⟩
  intro K hk
  obtain ⟨v,hv,h⟩ := ht i K hk
  exact ⟨v,hv,hs K hk v hv (fun A hA => disjoint_left.mp (hf K hk A hA) hv) h⟩

#print axioms cuts_and_circuits

end
end RailBridge.Paired
