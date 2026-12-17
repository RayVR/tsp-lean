import SquaresImplySA

/-!
The unordered edge `e` specifies the two ends of a path.
Its endpoints have degree one. A cut that separates them needs one path edge.
Each other nonconstant cut needs two.
-/

namespace PathSystems
open Finset Localizing StandardSA StandardSOS LiteralLifting

variable {V : Type} [Fintype V] [LinearOrder V]

/-- The right side of a degree or cut constraint after removal of the endpoint edge. -/
def rhs (e : Edge V) (s : Finset (Edge V)) : ℝ :=
  if e ∈ s then 1 else 2

/-- The signed tests on the unordered path system. -/
structure SA (e : Edge V) (t : ℕ) (y : Finset (Edge V) → ℝ) : Prop where
  normalized : y ∅ = 1
  truncated : ∀ S, t+1 < S.card → y S = 0
  test_nonneg : ∀ S N, S ∩ N.toFinset = ∅ → N.Nodup →
    S.card + N.length ≤ t → 0 ≤ eval y S N
  box_nonneg : ∀ S N, S ∩ N.toFinset = ∅ → N.Nodup →
    S.card + N.length ≤ t → ∀ i, 0 ≤ eval y (insert i S) N
  box_le : ∀ S N, S ∩ N.toFinset = ∅ → N.Nodup →
    S.card + N.length ≤ t → ∀ i, eval y (insert i S) N ≤ eval y S N
  degree : ∀ S N, S ∩ N.toFinset = ∅ → N.Nodup →
    S.card + N.length ≤ t → ∀ i, ∑ a ∈ incidentEdges i, eval y (insert a S) N =
      rhs e (incidentEdges i) * eval y S N
  subtour : ∀ S N, S ∩ N.toFinset = ∅ → N.Nodup →
    S.card + N.length ≤ t → ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      rhs e (cutEdges f) * eval y S N ≤ ∑ a ∈ cutEdges f, eval y (insert a S) N

/-- All moment and localizing matrices for the unordered path system. -/
structure SOS (e : Edge V) (r : ℕ) (y : Finset (Edge V) → ℝ) : Prop where
  normalized : y ∅ = 1
  truncated : ∀ S, 2*r < S.card → y S = 0
  psd : PSD r y
  lower_box_psd : ∀ a, PSD (r-1) fun U => y (insert a U)
  upper_box_psd : ∀ a, PSD (r-1) fun U => y U - y (insert a U)
  subtour_psd : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
    PSD (r-1) (linearResidual y (-rhs e (cutEdges f)) (cutEdges f) fun _ => 1)
  degree : ∀ S, S.card ≤ 2*r-1 → ∀ i, ∑ a ∈ incidentEdges i, y (insert a S) =
    rhs e (incidentEdges i) * y S

/-- Each monomial that uses the removed edge has value zero. -/
def drop (e : Edge V) (y : Finset (Edge V) → ℝ) (S : Finset (Edge V)) :=
  if e ∈ S then 0 else y S

end PathSystems
