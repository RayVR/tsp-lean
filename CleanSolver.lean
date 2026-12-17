import ExactSolver

namespace TourDecomposition.Clean
open Finset TreeBalance TSPRealTours SelectedCutTours

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "PortPair" => Finset V × Finset V

/-- The finite sets with at most one city. -/
def smallSets : Finset (Finset V) :=
  insert ∅ (univ.image singleton)

theorem mem_smallSets (s : Finset V) : s ∈ smallSets ↔ s.card ≤ 1 := by
  constructor
  · intro hs
    rcases mem_insert.mp hs with rfl|hs
    · simp
    · obtain ⟨v,_,rfl⟩ := mem_image.mp hs
      simp
  · intro hs
    by_cases he : s = ∅
    · simp [smallSets,he]
    · obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr he
      have hsingle : s = {v} := by
        apply eq_singleton_iff_unique_mem.mpr
        exact ⟨hv,fun x hx => card_le_one.mp hs x hx v hv⟩
      simp [smallSets,hsingle]

/-- The pairs with at most one port in each direction. -/
def cleanPairs : Finset PortPair := smallSets ×ˢ smallSets

/-- Accept a local state when each direction has at most one port. -/
def pass (_C : Finset V) (p : PortPair) : Bool :=
  decide (p.1.card ≤ 1 ∧ p.2.card ≤ 1)

theorem pass_eq_true (C : Finset V) (p : PortPair) :
    pass C p = true ↔ p ∈ cleanPairs := by
  simp [pass,cleanPairs,mem_smallSets]

theorem smallSets_card_le : (smallSets (V := V)).card ≤ Fintype.card V + 1 := by
  unfold smallSets
  exact (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans card_univ.le) 1)

theorem cleanPairs_card_le : (cleanPairs (V := V)).card ≤ (Fintype.card V + 1)^2 := by
  rw [cleanPairs,card_product,pow_two]
  exact Nat.mul_le_mul smallSets_card_le smallSets_card_le

/-- A clean hierarchy gives an exact minimum tour without a rebalance step. -/
theorem solve_clean_exact (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ) (q : V → V → ℚ) (r : V)
    (hs : ∀ u v, q u v = q v u)
    (hg : ∀ P ∈ T.sides, ∀ u v x y, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
      u ≠ x → v ≠ y → q u x + q v y ≤ q u v + q x y) :
    let c := fun u v => (q u v : ℝ)
    IsTour r (solve q r pass T) ∧ ∀ l, IsTour r l →
      pathCost c r (solve q r pass T) r ≤ pathCost c r l r := by
  intro c
  let s := fun (P : Finset V) (v : V) => decide (v ∈ P)
  obtain ⟨l,ht,ho,hcuts⟩ := simultaneous_weak_cuts c
    (fun u v => by change (q u v : ℝ) = (q v u : ℝ); exact_mod_cast hs u v)
    s T.sides (fun _ => ∅) r
    (compatible_sets (T.toSplitSystem hT hu)) (by
      intro P hP u v x y h₁ h₂ h₃ h₄ _ _ _ _ h₅ h₆
      dsimp only [c]
      exact_mod_cast hg P hP u v x y (by simpa [s] using h₁) (by simpa [s] using h₂)
        (by simpa [s] using h₃) (by simpa [s] using h₄) h₅ h₆)
  refine solve_exact q r pass (fun _ => cleanPairs) pass_eq_true T hT hu Prod.fst
    (fun _ => Or.inl rfl) ht ho ?_
  intro C hC
  have hside : C ∈ T.sides := mem_union_left _ hC
  have hin : (entries (s C) r l).card ≤ 1 := by
    simpa using (hcuts C hside).1
  have hout : (entries (s C)ᶜ r l).card ≤ 1 := by
    simpa using (hcuts C hside).2.1
  rw [ports_owned Prod.fst (fun _ => Or.inl rfl) C ht]
  apply (pass_eq_true C _).mpr
  rw [cleanPairs,mem_product]
  constructor
  · rw [mem_smallSets]
    exact card_image_le.trans hin
  · rw [mem_smallSets]
    apply card_image_le.trans
    have heq : (fun v => decide (v ∉ C)) = (s C)ᶜ := by
      funext v
      simp [s]
    rw [heq]
    exact hout

/-- Each table of the clean solver has a quadratic number of states. -/
theorem runTable_card_clean (q : V → V → ℚ) (r : V) (T : BinTree V) :
    (runTable q r pass T).card ≤ 27 * (Fintype.card V + 1)^2 := by
  rw [runTable_eq q r pass (fun _ => cleanPairs) pass_eq_true]
  refine (table_card (fun u v => (q u v : ℝ)) r (fun _ => cleanPairs) T 1 ?_).trans ?_
  · intro p hp
    rw [← pass_eq_true T.leaves p] at hp
    simpa [pass] using hp
  · norm_num
    simpa [Nat.mul_comm] using
      Nat.mul_le_mul_right 27 (cleanPairs_card_le (V := V))

#print axioms mem_smallSets
#print axioms pass_eq_true
#print axioms cleanPairs_card_le
#print axioms solve_clean_exact
#print axioms runTable_card_clean

end TourDecomposition.Clean
