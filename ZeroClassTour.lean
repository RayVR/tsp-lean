import DirectedExpansion
import TourArcs

/-!
# Tours through zero-distance classes
-/

namespace FractionalCuts

open TSPRealTours

noncomputable section

private theorem pathCost_insert_le {V : Type} (c : V → V → ℝ)
    (htriangle : ∀ x y z, c x z ≤ c x y + c y z)
    (x y z : V) (l : List V) :
    pathCost c x l z ≤ c x y + pathCost c y l z := by
  cases l with
  | nil => exact htriangle x y z
  | cons w l =>
      simp only [pathCost]
      linarith [htriangle x y w]

private theorem pathCost_le_of_sublist {V : Type} (c : V → V → ℝ)
    (htriangle : ∀ x y z, c x z ≤ c x y + c y z)
    {l₁ l₂ : List V} (hsub : l₁.Sublist l₂) (x z : V) :
    pathCost c x l₁ z ≤ pathCost c x l₂ z := by
  induction hsub generalizing x with
  | slnil => rfl
  | cons y hsub ih =>
      exact (pathCost_insert_le c htriangle x y z _).trans
        (add_le_add_left (ih y) _)
  | cons₂ y hsub ih =>
      simp only [pathCost]
      exact add_le_add_left (ih y) _

/-- If a closed walk includes each class, some tour has the same cost or less. -/
theorem zero_class_tour {V : Type} [Fintype V] [DecidableEq V]
    (d : V → V → ℕ)
    (hsymm : ∀ x y, d x y = d y x)
    (hdiag : ∀ x, d x x = 0)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (a : V) (l : List V)
    (hcover : ∀ x, ∃ y ∈ a :: l, d x y = 0) :
    ∃ s, IsTour a s ∧
      pathCost (fun u v ↦ (d u v : ℝ)) a s a ≤
        pathCost (fun u v ↦ (d u v : ℝ)) a l a := by
  let r : Setoid V :=
    { r := fun x y ↦ d x y = 0
      iseqv := ⟨hdiag, fun {x y} hxy ↦ by simpa [hsymm y x] using hxy,
        fun {x y z} hxy hyz ↦ Nat.eq_zero_of_le_zero (by
          simpa [hxy, hyz] using htriangle x y z)⟩ }
  let Q := Quotient r
  let p : V → Q := Quotient.mk r
  have hp : Function.Surjective p := Quotient.mk_surjective
  letI : DecidableEq Q := Classical.decEq Q
  letI : Fintype Q := Fintype.ofSurjective p hp
  have hrespect : ∀ x y x' y', r x x' → r y y' →
      (d x y : ℝ) = (d x' y' : ℝ) := by
    intro x y x' y' hxx' hyy'
    change d x x' = 0 at hxx'
    change d y y' = 0 at hyy'
    have hx'x : d x' x = 0 := by simpa [hsymm x' x] using hxx'
    have hy'y : d y' y = 0 := by simpa [hsymm y' y] using hyy'
    have h₁ := htriangle x x' y
    have h₂ := htriangle x' y' y
    have h₃ := htriangle x' x y'
    have h₄ := htriangle x y y'
    have : d x y = d x' y' := by omega
    exact_mod_cast this
  let c : Q → Q → ℝ := Quotient.lift₂ (fun x y ↦ (d x y : ℝ)) hrespect
  have hcdiag : ∀ q, c q q = 0 := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    simp [c, hdiag]
  have hfiber : ∀ q v, v ∈ DirectedExpansion.fiberOrder p hp q ↔ p v = q := by
    intro q v
    constructor
    · intro hv
      simp only [DirectedExpansion.fiberOrder, List.mem_cons, Finset.mem_toList,
        Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with rfl | hv
      · exact DirectedExpansion.fiberRep_spec p hp q
      · exact hv.2
    · intro hv
      by_cases heq : v = DirectedExpansion.fiberRep p hp q
      · exact List.mem_cons.mpr (Or.inl heq)
      · apply List.mem_cons.mpr
        exact Or.inr (Finset.mem_toList.mpr (Finset.mem_erase.mpr
          ⟨heq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩))
  let root := DirectedExpansion.cloneRoot p hp (p a)
  let tail := DirectedExpansion.cloneTail p hp (p a) (l.map p)
  have hfull : ∀ v, v ∈ DirectedExpansion.cloneOrder p hp (p a) (l.map p) := by
    intro v
    obtain ⟨y, hy, hzero⟩ := hcover v
    have hpvy : p v = p y := Quotient.sound hzero
    rw [DirectedExpansion.cloneOrder, List.mem_flatMap]
    refine ⟨p y, ?_, (hfiber (p y) v).mpr hpvy⟩
    exact List.mem_map.mpr ⟨y, hy, rfl⟩
  have horder : DirectedExpansion.cloneOrder p hp (p a) (l.map p) = root :: tail := by
    simp [root, tail, DirectedExpansion.cloneTail, DirectedExpansion.cloneOrder,
      DirectedExpansion.cloneRoot, DirectedExpansion.fiberOrder]
  let short := (tail.filter fun v ↦ v ≠ root).dedup
  have hshort : IsTour root short := by
    refine ⟨List.nodup_dedup _, by simp [short], fun v ↦ ?_⟩
    by_cases hvr : v = root
    · exact Or.inl hvr
    · apply Or.inr
      apply List.mem_dedup.mpr
      apply List.mem_filter.mpr
      refine ⟨?_, by simpa using hvr⟩
      have hv := hfull v
      rw [horder, List.mem_cons] at hv
      exact hv.resolve_left hvr
  have hrealTriangle : ∀ x y z,
      (d x z : ℝ) ≤ (d x y : ℝ) + (d y z : ℝ) := by
    intro x y z
    exact_mod_cast htriangle x y z
  have hshortCost :
      pathCost (fun u v ↦ (d u v : ℝ)) root short root ≤
        pathCost (fun u v ↦ (d u v : ℝ)) root tail root := by
    apply pathCost_le_of_sublist _ hrealTriangle
    exact (List.dedup_sublist _).trans List.filter_sublist
  have hwalkCost :
      pathCost (fun u v ↦ (d u v : ℝ)) root tail root =
        pathCost (fun u v ↦ (d u v : ℝ)) a l a := by
    have hproject := DirectedExpansion.projected_cost p hp c hcdiag (p a) (l.map p)
    have hright : pathCost c (p a) (l.map p) (p a) =
        pathCost (fun u v ↦ (d u v : ℝ)) a l a := by
      rw [DirectedProjection.pathCost_map p c a l a]
      simp [c, p]
    rw [hright] at hproject
    simpa [root, tail, c, p] using hproject
  by_cases hra : root = a
  · refine ⟨short, ?_, ?_⟩
    · simpa [hra] using hshort
    · simpa [hra] using hshortCost.trans_eq hwalkCost
  · have har : a ≠ root := fun h ↦ hra h.symm
    have haShort : a ∈ short := (hshort.2.2 a).resolve_left har
    obtain ⟨u, v, huv⟩ := List.append_of_mem haShort
    rw [huv] at hshort hshortCost
    refine ⟨v ++ root :: u, SelectedCutTours.rotate_isTour root a u v hshort, ?_⟩
    rw [← SelectedCutTours.rotate_cost (fun x y ↦ (d x y : ℝ)) root a u v]
    exact hshortCost.trans_eq hwalkCost

#print axioms zero_class_tour

end

end FractionalCuts
