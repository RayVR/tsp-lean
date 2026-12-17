import QuartetBreakpoints
import QuartetBounds

namespace TourDecomposition.Quartet
open Finset TreeBalance TSPRealTours LocalObstructions FindDefect

variable {V : Type*} [LinearOrder V] [Fintype V]

instance (q : V → V → ℚ) (ε : ℚ) (S : Finset V) : Decidable (QuartetMargin q S ε) := by
  unfold QuartetMargin WinsMargin
  infer_instance

omit [Fintype V] in
theorem margin_local (q : V → V → ℚ) (ε : ℚ) (S : Finset V) :
    (Good q S ∧ QuartetMargin q S ε) ↔
      ∀ A ⊆ S, A.card ≤ 5 → Good q A ∧ QuartetMargin q A ε := by
  constructor
  · rintro ⟨hg,hm⟩ A hA _
    exact ⟨hg.subset hA, fun a ha b hb c hc d hd => hm a (hA ha) b (hA hb) c (hA hc) d (hA hd)⟩
  · intro h
    refine ⟨(good_local q S).mpr (fun A ha n => (h A ha n).1),?_⟩
    intro a ha b hb c hc d hd
    let A : Finset V := {a,b,c,d}
    have hA : A ⊆ S :=
      insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
    have hn : A.card ≤ 5 := by
      unfold A
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (by simp)))))
    exact (h A hA hn).2 a (by simp [A]) b (by simp [A]) c (by simp [A]) d (by simp [A])

omit [LinearOrder V] [Fintype V] in
theorem margin_gauge (q : V → V → ℚ) (p : V → ℚ) (S : Finset V) (ε : ℚ) :
    QuartetMargin (fun x y => q x y + p x + p y) S ε ↔ QuartetMargin q S ε := by
  have he : WinsMargin (fun x y => q x y + p x + p y) ε = WinsMargin q ε := by
    funext a b c d
    apply propext
    simp only [WinsMargin]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  unfold QuartetMargin
  rw [wins_gauge,he]

/-- Select one minimum set of exceptions before the costs change. -/
def robustExceptions (q : V → V → ℚ) (ε : ℚ) : Finset V :=
  minimumDeletion (fun S => Good q S ∧ QuartetMargin q S ε)

theorem robust_spec (q : V → V → ℚ) (ε : ℚ) :
    let D := robustExceptions q ε
    (Good q Dᶜ ∧ QuartetMargin q Dᶜ ε) ∧
      ∀ E : Finset V, Good q Eᶜ ∧ QuartetMargin q Eᶜ ε → D.card ≤ E.card :=
  minimumDeletion_spec (fun S => Good q S ∧ QuartetMargin q S ε)
    ⟨good_empty q,by simp [QuartetMargin]⟩ (margin_local q ε)

theorem robust_zero (q : V → V → ℚ) : robustExceptions q 0 = exceptions q := by
  apply minimumDeletion_congr
  intro S
  refine and_iff_left_of_imp fun _ a _ b _ c _ d _ _ _ _ _ _ _ hw => ?_
  simpa [WinsMargin] using hw

theorem robust_gauge (q : V → V → ℚ) (p : V → ℚ) (ε : ℚ) :
    robustExceptions (fun x y => q x y + p x + p y) ε = robustExceptions q ε := by
  apply minimumDeletion_congr
  intro S
  rw [good_gauge,margin_gauge]

theorem robust_card_mono (q : V → V → ℚ) :
    Monotone fun ε => (robustExceptions q ε).card := by
  intro ε ε' h
  obtain ⟨hg,hm⟩ := (robust_spec q ε').1
  exact (robust_spec q ε).2 _ ⟨hg,quartetMargin_mono h hm⟩

/-- Only quartet breakpoints can change the selected set. -/
theorem robust_constant {q : V → V → ℚ} {ε ε' : ℚ} (he : 0 ≤ ε) (he' : 0 ≤ ε')
    (h : breakpointsLE q ε = breakpointsLE q ε') :
    robustExceptions q ε = robustExceptions q ε' :=
  minimumDeletion_congr fun _ => good_margin_eq_of_breakpointsLE_eq he he' h

/-- A different strict tree for each perturbation cannot decrease the fixed budget. -/
theorem robust_budget_iff (q : V → V → ℚ) (hs : ∀ i j, q i j = q j i)
    (ε : ℚ) (he : 0 ≤ ε) (r : V) (k : ℕ) :
    (robustExceptions q ε).card ≤ k ↔
      ∃ D : Finset V, D.card ≤ k ∧
        ∀ c : V → V → ℚ, (∀ i j, c i j = c j i) → Within q c Dᶜ ε → HasStrictTree c Dᶜ := by
  have hiff (S : Finset V) := (perturbation_trees_iff_uniform (S := S) hs he).trans
    (uniform_tree_iff_good_quartetMargin q hs S ε he r)
  obtain ⟨hgood,hmin⟩ := robust_spec q ε
  exact ⟨fun h => ⟨_,h,(hiff _).mpr hgood⟩,fun ⟨D,hD,h⟩ => (hmin D ((hiff _).mp h)).trans hD⟩

/-- Use the nominal costs for the tree and the actual costs for the tour. -/
def robustSolve (q : V → V → ℚ) (ε : ℚ) (c : V → V → ℚ) (r : V) : List V :=
  let D := robustExceptions q ε
  rankSolve c r (GlobalPorts.pass fun _ => D) (tree q Dᶜ r)

/-- Arbitrary changes at the selected cities are permitted. -/
theorem robustSolve_exact (q c : V → V → ℚ) (p : V → ℚ) (ε : ℚ) (r : V)
    (hq : ∀ i j, q i j = q j i) (hc : ∀ i j, c i j = c j i)
    (hw : Within (fun i j => q i j + p i + p j) c (robustExceptions q ε)ᶜ ε) :
    let d := fun i j => (c i j : ℝ)
    IsTour r (robustSolve q ε c r) ∧
      ∀ l, IsTour r l → pathCost d r (robustSolve q ε c r) r ≤ pathCost d r l r := by
  obtain ⟨hg,hm⟩ := (robust_spec q ε).1
  obtain ⟨ht,hu,hstrict⟩ := hg.tree_spec hq r
  have h := strict_sides_of_margin_within_gauge (margins_of_quartetMargin hq hstrict hm) hw
  exact GlobalPorts.rankSolve_global_exact _ ht hu (robustExceptions q ε) c r hc
    (strictSides_to_globalWeak rfl h)

theorem robustSolve_zero (q : V → V → ℚ) (r : V) : robustSolve q 0 q r = solve q r := by
  simp only [robustSolve,robust_zero,solve]

theorem robustSolve_gauge (q c : V → V → ℚ) (p p' : V → ℚ) (ε : ℚ) (r : V) :
    robustSolve (fun i j => q i j + p i + p j) ε (fun i j => c i j + p' i + p' j) r =
      robustSolve q ε c r := by
  simp only [robustSolve,robust_gauge,tree_gauge,rankSolve_add_potentials]

/-- Count the search nodes, table entries and candidate joins at the minimum robust budget. -/
theorem robustSolve_counts (q c : V → V → ℚ) (hs : ∀ i j, q i j = q j i) (ε : ℚ) (r : V) :
    let n := Fintype.card V
    let D := robustExceptions q ε
    let k := D.card
    let M := 4 * 16^k * (n+1)^2
    let t := tree q Dᶜ r
    let pass := GlobalPorts.pass fun _ => D
    let g := fun S => Good q S ∧ QuartetMargin q S ε
    ((List.range k).findSome? (findDeletion g) = none ∧ findDeletion g k = some D) ∧
    (smallSets (V := V)).card ≤ n^5 ∧
    16 * (∑ i ∈ range (k+1), searchNodes i (badSets g)) +
        4 * (k+1) + 5 ≤ 5^(k+2) ∧
    (∀ s, (rankRunTable c r pass s).card ≤ M) ∧
    rankCandidateCount c r pass t ≤ n * (n+1)^2 + (n-1) * M^2 := by
  intro n D k M t pass g
  obtain ⟨ht,hu,_⟩ := (robust_spec q ε).1.1.tree_spec hs r
  exact ⟨first_budget g ⟨good_empty q,by simp [QuartetMargin]⟩ (margin_local q ε),
    smallSets_card_le,total_search_bound g k,GlobalPorts.rankRunTable_global_card D le_rfl c r,
    rankCandidateCount_global_le t ht hu D le_rfl c r⟩

#print axioms robust_budget_iff
#print axioms robust_card_mono
#print axioms robust_constant
#print axioms robustSolve_exact
#print axioms robustSolve_zero
#print axioms robustSolve_gauge
#print axioms robustSolve_counts

end TourDecomposition.Quartet
