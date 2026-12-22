import PrismStates

/-!
# Ten cuts suffice on the prism line graph

The root is in the complement of each set.
A path to the root in one color must use a cut edge of that color.
-/

namespace RailBridge.PrismStars
open Paired Finset

def shore : Fin 10 → Finset V :=
  ![{1,4,7},{1,4,6},{1,3,7},{0,3,5},{0,2,6},{0,2,5},
    {0,1,3,5,7},{0,1,3,4,6,7},{0,1,2,4,6},{0,1,2,3,5,6}]

def label (k : Fin 10) : Option V → Bool :=
  Option.elim' false (fun v => decide (v ∈ shore k))

def passes (x : E → Bool) : Prop :=
  ∀ k c, (∀ d, x d = c → label k (graph d).1 = label k (graph d).2) →
    ∀ v ∈ shore k, ∀ j, x (edges (some v) j) ≠ c

def threshold : Fin 4 → ℕ := ![0,3,4,1]

def score (x : E → Bool) := (univ.filter (mono x)).card

def hits (x : E → Bool) := univ.filter fun v => x (left v) = x (right v) ∧ ¬mono x v

private def test (x : E → Bool) : Prop :=
  (hits x).card ≤ 1 → score x < threshold (cutState (x ∘ edges none)) → ¬passes x

set_option maxHeartbeats 3200000 in
private theorem table (x : E → Bool) (hx : Parity graph x) : test x := by
  have h : ∀ a b c d e f g h i j : Bool, test (fill a b c d e f g h i j) := by
    unfold test passes
    decide +kernel
  rw [fill_eq _ hx]
  exact h _ _ _ _ _ _ _ _ _ _

/-- The three root splits have lower bounds of three, four and one monochromatic stars. -/
theorem lower (x : E → Bool) (hx : Parity graph x)
    (hh : (hits x).card ≤ 1) (hc : passes x) :
    threshold (cutState (x ∘ edges none)) ≤ score x :=
  le_of_not_gt fun hl => table x hx hh hl hc

#print axioms lower
end RailBridge.PrismStars
