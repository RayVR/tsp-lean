import JoinPathPoint
import RailPathJoin
import RelabelPoint

/-!
# Four arbitrary paths with a square at each end

Each city belongs to one path. A path of length zero has one city.
The two squares use the same order of the four paths.
-/

namespace RailBridge.Join

open Finset FractionalCuts CutObjectives

noncomputable section

abbrev SquareRail := Bool ⊕ Bool
abbrev SquareEdge := (Bool × Bool) ⊕ (Bool × Bool)

def squareEdges : SquareEdge → SquareRail × SquareRail
  | .inl (_, false) => (.inl false, .inl true)
  | .inl (_, true) => (.inr false, .inr true)
  | .inr (_, r) => (.inl r, .inr r)

def squarePort (s second : Bool) : Fin 4 :=
  match s, second with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

def squarePorts : SquareEdge → Fin 4 × Fin 4
  | .inl (s, _) => (squarePort s false, squarePort s false)
  | .inr (s, _) => (squarePort s true, squarePort s true)

theorem squareEdges_loopless : ∀ e, (squareEdges e).1 ≠ (squareEdges e).2 := by decide

theorem squarePorts_valid (v : SquareRail) (q : Fin 4 → ℕ) :
    (∑ e, ((if (squareEdges e).1 = v then q (squarePorts e).1 else 0) +
      (if (squareEdges e).2 = v then q (squarePorts e).2 else 0))) = ∑ p, q p := by
  rcases v with r | r <;> cases r <;>
    simp [squareEdges, squarePorts, squarePort, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ] <;> omega

theorem squareEdges_cut : ∀ f : SquareRail → Bool,
    PathSubtour.Nonconstant f → 4 ≤ boundary squareEdges f := by
  unfold PathSubtour.Nonconstant
  decide

def squareLength (L M : Bool → ℕ) : SquareRail → ℕ
  | .inl r => L r
  | .inr r => M r

abbrev SquareCities (L M : Bool → ℕ) :=
  (Σ r : Bool, Fin (L r + 1)) ⊕ (Σ r : Bool, Fin (M r + 1))

@[simp] theorem pathPorts_squarePort (N : ℕ) (s second : Bool) :
    pathPorts N (squarePort s second) = pathTip N s := by
  cases s <;> cases second <;> simp [pathPorts, squarePort, pathTip]

def squarePoint (L M : Bool → ℕ) : SquareCities L M → SquareCities L M → ℝ :=
  let e := (Equiv.sumSigmaDistrib (fun v => Fin (squareLength L M v + 1))).symm
  let z := graphPoint 4 (pathExpansion squareEdges squarePorts (squareLength L M))
  fun u v => z (e u) (e v)

theorem rail_square_point (L M : Bool → ℕ) :
    SubtourFeasible (squarePoint L M) ∧
      ∀ c : SquareCities L M → SquareCities L M → ℝ,
        (∀ u v, c u v = c v u) →
        objective c (squarePoint L M) =
          (∑ r, ∑ i : Fin (L r),
            c (.inl ⟨r, i.castSucc⟩) (.inl ⟨r, i.succ⟩)) +
          (∑ r, ∑ i : Fin (M r),
            c (.inr ⟨r, i.castSucc⟩) (.inr ⟨r, i.succ⟩)) +
          (1 / 2 : ℝ) *
            ((∑ s, c (.inl ⟨false, pathTip (L false) s⟩)
                (.inl ⟨true, pathTip (L true) s⟩)) +
              (∑ s, c (.inr ⟨false, pathTip (M false) s⟩)
                (.inr ⟨true, pathTip (M true) s⟩)) +
              ∑ z : Bool × Bool,
                c (.inl ⟨z.1, pathTip (L z.1) z.2⟩)
                  (.inr ⟨z.1, pathTip (M z.1) z.2⟩)) := by
  let e : SquareCities L M ≃ Σ v, Fin (squareLength L M v + 1) :=
    (Equiv.sumSigmaDistrib (fun v => Fin (squareLength L M v + 1))).symm
  let z := graphPoint 4 (pathExpansion squareEdges squarePorts (squareLength L M))
  let x : SquareCities L M → SquareCities L M → ℝ := fun u v ↦ z (e u) (e v)
  have hz : SubtourFeasible z :=
    path_expansion_feasible squareEdges squareEdges_loopless squareEdges_cut
      squarePorts squarePorts_valid (squareLength L M)
  refine ⟨HalfCuts.subtourFeasible_relabel e hz, ?_⟩
  intro c hc
  let d := fun u v => c (e.symm u) (e.symm v)
  have hd : ∀ u v, d u v = d v u := fun _ _ => hc _ _
  have hde (u v : SquareCities L M) : d (e u) (e v) = c u v := by simp [d]
  calc
    objective c x = objective d z := by
      simpa only [x, hde] using HalfCuts.objective_relabel e d z
    _ = (∑ v, ∑ i : Fin (squareLength L M v),
          d ⟨v, i.castSucc⟩ ⟨v, i.succ⟩) +
        (1 / 2 : ℝ) * ∑ a,
          d (external squareEdges squarePorts
            (fun v ↦ pathPorts (squareLength L M v)) a).1
            (external squareEdges squarePorts
              (fun v ↦ pathPorts (squareLength L M v)) a).2 :=
      path_expansion_cost squareEdges squarePorts (squareLength L M) d hd
    _ = _ := by
      simp only [d, squareLength, external, squareEdges,
        squarePorts, pathPorts_squarePort, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_bool]
      ring!

#print axioms squareEdges_loopless
#print axioms squarePorts_valid
#print axioms squareEdges_cut
#print axioms rail_square_point

end
end RailBridge.Join
