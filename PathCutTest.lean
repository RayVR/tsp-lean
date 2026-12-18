import PathReach

/-!
# Executable forward-set certificates

The checker uses integer costs and Boolean prior exclusions.
The two sets rule out each direction of the endpoint pair.
-/

namespace PathCutTest

/-- Viability of an internal edge for integer costs. -/
def IntViable {n : ℕ} (cost : Fin n → Fin n → ℤ)
    (prior : Fin n → Fin n → Bool) (a b x y : Fin n) : Prop :=
  x ≠ y ∧ cost a b + cost x y ≤ cost a x + cost b y ∧ prior x y = false

/-- Check two incomparable forward-closed sets. -/
def accepts {n : ℕ} (cost : Fin n → Fin n → ℤ)
    (prior : Fin n → Fin n → Bool) (a b : Fin n)
    (left right : List (Fin n)) : Bool :=
  let vertices := (Finset.univ.erase a).erase b
  let leftSet := left.toFinset
  let rightSet := right.toFinset
  letI (S : Finset (Fin n)) :
      Decidable (PathReach.ForwardClosed vertices (IntViable cost prior a b) S) := by
    unfold PathReach.ForwardClosed IntViable
    infer_instance
  decide (a ≠ b ∧ ¬leftSet ⊆ rightSet ∧ ¬rightSet ⊆ leftSet ∧
    PathReach.ForwardClosed vertices (IntViable cost prior a b) leftSet ∧
    PathReach.ForwardClosed vertices (IntViable cost prior a b) rightSet)

/-- The Boolean result states its finite checks. -/
theorem accepts_eq_true_iff {n : ℕ} (cost : Fin n → Fin n → ℤ)
    (prior : Fin n → Fin n → Bool) (a b : Fin n)
    (left right : List (Fin n)) :
    accepts cost prior a b left right = true ↔
      let vertices := (Finset.univ.erase a).erase b
      let leftSet := left.toFinset
      let rightSet := right.toFinset
      a ≠ b ∧ ¬leftSet ⊆ rightSet ∧ ¬rightSet ⊆ leftSet ∧
        PathReach.ForwardClosed vertices (IntViable cost prior a b) leftSet ∧
        PathReach.ForwardClosed vertices (IntViable cost prior a b) rightSet := by
  simp [accepts]

/-- Integer viability is equivalent to viability after a cast to real costs. -/
theorem intViable_iff {n : ℕ} (cost : Fin n → Fin n → ℤ)
    (prior : Fin n → Fin n → Bool) (a b x y : Fin n) :
    IntViable cost prior a b x y ↔
      PathExclusion.Viable (fun i j => (cost i j : ℝ))
        (fun i j => prior i j = true) a b x y := by
  simp only [IntViable, PathExclusion.Viable]
  constructor
  · rintro ⟨hxy, hle, hprior⟩
    refine ⟨hxy, ?_, ?_⟩
    · exact_mod_cast hle
    · simp [hprior]
  · rintro ⟨hxy, hle, hprior⟩
    refine ⟨hxy, ?_, ?_⟩
    · exact_mod_cast hle
    · cases hp : prior x y <;> simp_all

/-- No optimal tour uses the endpoint pair if the checker accepts the two sets. -/
theorem accepted_excludes {n : ℕ} (cost : Fin n → Fin n → ℤ)
    (prior : Fin n → Fin n → Bool) (a b : Fin n)
    (left right : List (Fin n))
    (haccept : accepts cost prior a b left right = true)
    (hcostSymm : ∀ i j, cost i j = cost j i)
    (hpriorSymm : ∀ i j, prior i j = prior j i)
    (havoid : PathPropagation.AllOptimalAvoid
      (fun i j => (cost i j : ℝ)) (fun i j => prior i j = true)) :
    ∀ r tour, PathExclusion.Optimal (fun i j => (cost i j : ℝ)) r tour →
      (a, b) ∉ SelectedCutTours.arcs r tour r ∧
      (b, a) ∉ SelectedCutTours.arcs r tour r := by
  rw [accepts_eq_true_iff] at haccept
  rcases haccept with ⟨hab, hleftRight, hrightLeft, hleftClosed, hrightClosed⟩
  apply PathReach.propagate_closed_pair
    (cost := fun i j => (cost i j : ℝ))
    (ruledOut := fun i j => prior i j = true)
    (fun i j => congrArg (fun z : ℤ => (z : ℝ)) (hcostSymm i j))
    (fun i j => by change prior i j = true ↔ prior j i = true; rw [hpriorSymm i j])
    havoid hab left.toFinset right.toFinset
    hleftRight hrightLeft
  · constructor
    · exact hleftClosed.1
    · intro x hx y hy hxy
      apply hleftClosed.2 x hx y hy
      exact (intViable_iff cost prior a b x y).mpr hxy
  · constructor
    · exact hrightClosed.1
    · intro x hx y hy hxy
      apply hrightClosed.2 x hx y hy
      exact (intViable_iff cost prior a b x y).mpr hxy

section
private def fourCost (i j : Fin 4) : ℤ :=
  if i = j then 0 else if i.val < 2 ∧ j.val < 2 then 3 else 1

#guard accepts fourCost (fun _ _ => false) 0 1 [2] [3]
#guard !accepts fourCost (fun _ _ => false) 0 1 [2] [2,3]
#guard !accepts fourCost (fun _ _ => false) 0 1 [0,2] [3]
#guard !accepts (fun _ _ : Fin 4 => 1) (fun _ _ => false) 0 1 [2] [3]
end

#print axioms accepts_eq_true_iff
#print axioms intViable_iff
#print axioms accepted_excludes

end PathCutTest
