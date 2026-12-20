import GateRing

/-!
# Cut tariffs for the gate ring

Each gate cut has a tariff of 12.
Each full rail cut has a tariff of 7.
Each rail also has five prefix cuts and five suffix cuts.
Each prefix cut and each suffix cut has a tariff of 1.
The bill for each edge is equal to two times the edge price.
-/

namespace GateRing

open Finset RailBridge

abbrev Index := I ⊕ (I × Bool) ⊕ (I × Bool × Bool × Fin 5)

private def slot (k : Fin 16) : Bool ⊕ Bool × Fin 6 :=
  ![.inr (false, 0), .inr (true, 0), .inl false, .inl false,
    .inr (false, 5), .inr (true, 5), .inl true, .inl true,
    .inr (false, 1), .inr (false, 2), .inr (false, 3), .inr (false, 4),
    .inr (true, 1), .inr (true, 2), .inr (true, 3), .inr (true, 4)] k

def mark : Index → V → Bool
  | .inl g, (j, k) => match slot k with
    | .inl s => decide ((if s then j + 1 else j) = g)
    | .inr _ => false
  | .inr (.inl (i, b)), (j, k) => match slot k with
    | .inr (c, _) => decide (j = i ∧ c = b)
    | .inl _ => false
  | .inr (.inr (i, b, s, p)), (j, k) => match slot k with
    | .inr (c, q) => decide (j = i ∧ c = b ∧ if s then p.val < q.val else q.val ≤ p.val)
    | .inl _ => false

def tariff : Index → ℕ
  | .inl _ => 12
  | .inr (.inl _) => 7
  | .inr (.inr _) => 1

def bill (u v : V) : ℕ :=
  ∑ i, tariff i * jump (mark i u) (mark i v)

theorem tariff_sum : (∑ i, tariff i) = 138 := by decide +kernel

theorem marked : ∀ i, ∃ u v, mark i u ≠ mark i v := by decide +kernel

theorem charge_edges (e : E) : bill (edge e).1 (edge e).2 = 2 * price e := by
  revert e
  decide +kernel

#print axioms tariff_sum
#print axioms marked
#print axioms charge_edges

end GateRing
