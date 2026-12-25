import CapRowCounts
import FreePairExchanges

/-!
# The edges of a row before the exchanges

Extend each path by the cap successor at each end. A step has distance one
in this list. A skip has distance two. The first and last skips are shortcuts.
-/

namespace RailBridge.Subdivision.Triangles

open Finset CircuitSwitch

noncomputable section

variable {I : Type} {n : ℕ} {R : Equiv.Perm (I × Bool)}

/-- Positions one through `n+3` are the path cities in order. -/
def word (R : Equiv.Perm (I × Bool)) (n : ℕ) (i : I) : ℕ → City I (n+2)
  | 0 => tip _ (R (i,false))
  | t+1 => if h : t < n+3 then (i,⟨t,h⟩) else tip _ (R (i,true))

theorem word_city (R : Equiv.Perm (I × Bool)) (i : I) (t : Fin (n+3)) :
    word R n i (t.val+1) = (i,t) := by simp [word]

theorem word_top (R : Equiv.Perm (I × Bool)) (n : ℕ) (i : I) :
    word R n i (n+4) = tip _ (R (i,true)) := by simp [word]

theorem word_ne (hR : ∀ p, p.1 ≠ (R p).1) (i : I) {a b : ℕ}
    (hab : a < b) (hb : b ≤ n+4) (hd : b ≤ a+3) :
    word R n i a ≠ word R n i b := by
  cases b with
  | zero => omega
  | succ b =>
    cases a with
    | zero =>
      rw [word,word,dif_pos (show b < n+3 by omega)]
      exact fun h => hR (i,false) (congrArg (fun v : City I (n+2) => v.1) h.symm)
    | succ a =>
      rw [word,dif_pos (show a < n+3 by omega),word]
      split
      · intro h
        have := congrArg (fun v : City I (n+2) => v.2.val) h
        dsimp only at this
        omega
      · exact fun h => hR (i,true) (congrArg (fun v : City I (n+2) => v.1) h)

def leg (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ) (i : I) (t : ℕ) :=
  c (word R n i t) (word R n i (t+1))

def jump (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ) (i : I) (t : ℕ) :=
  c (word R n i t) (word R n i (t+2))

namespace CapRow

variable (d : CapRow R)

/-- A duplicate replaces one end step with two edges into the next tip. -/
def straight (n : ℕ) (i : I) (t : ℕ) : ℕ :=
  if t = 0 then d.x (i,false) else if t = n+3 then d.x (i,true) else
  if t = 1 then 1 - d.y (i,false) else if t = n+2 then 1 - d.y (i,true) else d.u i

/-- The marked paths use both strands. -/
def across (n : ℕ) (i : I) (t : ℕ) : ℕ :=
  if t = 0 then d.y (i,false) else if t = n+2 then d.y (i,true) else 1 - d.u i

/-- The contribution of one path includes all the edges that it sends to a cap. -/
def price (c : City I (n+2) → City I (n+2) → ℝ) (i : I) : ℝ :=
  (∑ t ∈ range (n+4), (d.straight n i t : ℝ) * leg R c i t) +
    ∑ t ∈ range (n+3), (d.across n i t : ℝ) * jump R c i t

theorem price_nonneg {c : City I (n+2) → City I (n+2) → ℝ}
    (hc : ∀ u v, 0 ≤ c u v) (i : I) : 0 ≤ d.price c i :=
  add_nonneg (sum_nonneg fun _ _ => mul_nonneg (by positivity) (hc _ _))
    (sum_nonneg fun _ _ => mul_nonneg (by positivity) (hc _ _))

private theorem weighted {V : Type} (s : Finset ℕ) (w : ℕ → ℕ) (f g : ℕ → V)
    (h : ∀ t ∈ s, f t ≠ g t) :
    EdgeSum (fun c => ∑ t ∈ s, (w t : ℝ) * c (f t) (g t)) := by
  let e : (Σ t : ↥s, Fin (w t.val)) → V × V := fun j => (f j.1.val,g j.1.val)
  refine ⟨_,inferInstance,e,fun j => h _ j.1.property,fun c _ => ?_⟩
  simp only [e,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact sum_coe_sort s (fun t => (w t : ℝ) * c (f t) (g t))

theorem edges (n : ℕ) (hR : ∀ p, p.1 ≠ (R p).1) (i : I) :
    EdgeSum (fun c : City I (n+2) → City I (n+2) → ℝ => d.price c i) := by
  refine EdgeSum.add
    (weighted (range (n+4)) (d.straight n i) (word R n i) (fun t => word R n i (t+1)) ?_)
    (weighted (range (n+3)) (d.across n i) (word R n i) (fun t => word R n i (t+2)) ?_) <;>
    intro t ht <;> rw [mem_range] at ht <;> apply word_ne hR i <;> omega

end CapRow

end
end RailBridge.Subdivision.Triangles
