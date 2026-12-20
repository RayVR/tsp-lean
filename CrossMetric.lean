import CrossJunction

/-!
# Cut prices for the two regions

Each path gives a group. Each long path has a second cut for its six internal vertices.
Each internal vertex also has a singleton cut.
The sum of the cut prices equals two times the edge price.
-/

namespace RailJunction

open Finset RailBridge

def price : E → ℕ
  | Sum.inl _ => 5
  | Sum.inr (Sum.inl _,_) => 0
  | Sum.inr (Sum.inr _,_) => 1

def linkPrice : Link → ℕ
  | Sum.inl (_,e) => price e
  | Sum.inr _ => 0

def localGroup (b : Bool) (v : V) : Bool ⊕ Bool × Fin 5 :=
  ![Sum.inl false, Sum.inr (b, 0), Sum.inr (b, 1), Sum.inr (b, 2),
    Sum.inr (b, 0), Sum.inr (b, 1), Sum.inr (b, 2), Sum.inr (b, 3),
    Sum.inr (b, 4), Sum.inl true, Sum.inr (b, 3), Sum.inr (b, 4),
    Sum.inr (b, 0), Sum.inr (b, 0), Sum.inr (b, 0), Sum.inr (b, 0),
    Sum.inr (b, 0), Sum.inr (b, 0), Sum.inr (b, 1), Sum.inr (b, 1),
    Sum.inr (b, 1), Sum.inr (b, 1), Sum.inr (b, 1), Sum.inr (b, 1)] v

def group : City → Bool ⊕ Bool × Fin 5
  | Sum.inl (b, v) => localGroup b v
  | Sum.inr c => Sum.inl c

abbrev Group := Bool ⊕ Bool × Fin 5
abbrev Index := Group ⊕ ((Bool × Fin 2) ⊕ (Bool × Fin 12))

def mark : Index → City → Bool
  | Sum.inl g, u => decide (group u = g)
  | Sum.inr (Sum.inl (b, i)), Sum.inl (a, v) =>
    decide (a = b ∧ 12 + 6 * i.val ≤ v.val ∧ v.val < 18 + 6 * i.val)
  | Sum.inr (Sum.inr (b, i)), Sum.inl (a,v) => decide (a = b ∧ v.val = 12 + i.val)
  | _, _ => false

def tariff : Index → ℕ
  | Sum.inl _ => 5
  | Sum.inr _ => 1

def bill (u v : City) : ℕ :=
  ∑ i, tariff i * jump (mark i u) (mark i v)

theorem tariff_sum : (∑ i, tariff i) = 88 := by decide +kernel

theorem marked : ∀ i, ∃ u v, mark i u ≠ mark i v := by decide +kernel

theorem charge_edges (e : Link) :
    bill (cross e).1 (cross e).2 = 2 * linkPrice e := by
  revert e
  decide +kernel

#print axioms tariff_sum
#print axioms marked
#print axioms charge_edges

end RailJunction
