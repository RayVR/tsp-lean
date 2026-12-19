import SquareSeries

/-!
# Which unit paths have a second copy?

Each mark is one row of a square. The two rows have the same number of doubled ends.
That number is zero for a matched square and one for each other square.
At a triangle disjoint from the squares, one of the three ends has a second copy.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

def corner (d s b : Bool) : Bool × Bool := if d then (b,s) else (s,b)

variable {I V J : Type}

def tip (v : I × Bool × Bool → V) (a : I → Bool) (i : I) (s b : Bool) : V :=
  v (i,corner (a i) s b)

def bit (b : Bool) : ℕ := if b then 1 else 0

structure State (v : I × Bool × Bool → V) (x : V → V → ℝ) (a : I → Bool)
    (D : V → Bool) (M : I → Bool) : Prop where
  unit : ∀ u w, 1 ≤ x u w → D u = D w
  count : ∀ i s, bit (M i) + bit (D (tip v a i s false)) + bit (D (tip v a i s true)) = 1
  triple : ∀ u w z, u ∉ Set.range v → x u w = 1/2 → x u z = 1/2 → w ≠ z →
    bit (D u) + bit (D w) + bit (D z) = 1

/-- Each unit path occurs two times in one third of the list. -/
structure Law [Fintype J] (v : I × Bool × Bool → V) (x : V → V → ℝ) (a : I → Bool)
    (D : J → V → Bool) (M : J → I → Bool) : Prop where
  valid : ∀ j, State v x a (D j) (M j)
  freq : ∀ u, 3 * (∑ j, bit (D j u)) = Fintype.card J

variable {v : I × Bool × Bool → V} {x : V → V → ℝ} {a : I → Bool}

theorem State.off {D : V → Bool} {M : I → Bool} (h : State v x a D M)
    {i : I} (hm : M i = true) (s b : Bool) : D (tip v a i s b) = false := by
  have hc := h.count i s
  cases b <;> cases h0 : D (tip v a i s false) <;>
    cases h1 : D (tip v a i s true) <;> simp_all [bit]

theorem State.unique_tip {D : V → Bool} {M : I → Bool} (h : State v x a D M)
    {i : I} (hm : M i = false) (s : Bool) :
    D (tip v a i s true) = !D (tip v a i s false) := by
  have hc := h.count i s
  cases h0 : D (tip v a i s false) <;> cases h1 : D (tip v a i s true) <;> simp_all [bit]

theorem Law.match_freq [Fintype J] {D : J → V → Bool} {M : J → I → Bool}
    (h : Law v x a D M) (i : I) : 3 * (∑ j, bit (M j i)) = Fintype.card J := by
  have hc := sum_congr (s₁ := univ) rfl fun j _ => (h.valid j).count i false
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at hc
  have h0 := h.freq (tip v a i false false)
  have h1 := h.freq (tip v a i false true)
  omega

#print axioms Law.match_freq

end
end SquareAxes
