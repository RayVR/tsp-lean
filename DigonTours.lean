import DigonBits
import PairLinks

/-!
# Three tours for a cycle of pairs

One walk uses each cross edge. A double row edge joins its two possible components.
The two other walks use complementary cross edges and complementary rail multiplicities.
These two walks omit the row edge of the first walk.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

theorem digon_tours [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ p, x ∈ L p)
    (hL : ∀ p, 2 ≤ (L p).length)
    (a : Equiv.Perm (V × Bool)) (t : V × Bool → Bool)
    (ha : ∀ p, p.1 ≠ (a p).1) (h2 : ∀ p, a (a p) = p)
    (hall : Connected (fun w : (V × Bool) × Bool => (w.1, (squareCaps a t w).1)) univ) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
    ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
        4 * ((∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) := by
  obtain ⟨z, _⟩ := hcover r
  obtain ⟨D, q, hD, hq, hsel, hz⟩ := digon_bits a t ha h2 z
  let h := fun p => decide (p = z)
  obtain ⟨l₀, h₀, he₀⟩ := square_walk r L hcover hL a t (fun _ => true)
    (fun _ => false) (fun _ => false) (fun _ => true) h
    (by simp) (by simp) (by simp)
    (pair_links a t (fun _ => true) _ _ _ ⟨z, by simp [h]⟩ hall (by simp) (by simp [h2]))
  let y := fun p => q p == D (sidePort a t p true).1
  have hw (s : Bool) :=
    let Q := fun p => q p ^^ s
    let H := fun p => D p ^^ s
    have hQ : ∀ p : V × Bool, if false then Q p = true else Q p ≠ Q (twin p) := by
      intro p
      cases s <;> simp [Q, hq p]
    square_walk r L hcover hL a t (fun _ => false) H y Q (fun _ => false)
      (by intro p; cases s <;> simp [y, Q, H])
      (by
        intro p
        rw [h2]
        have hd : H p ≠ H (a p) := by cases s <;> simp [H, hD p]
        cases hm : H p <;> cases hn : H (a p) <;> simp_all)
      hQ
      (pair_links a t (fun _ => false) Q y (fun _ => false)
        ⟨a z, Or.inr (Or.inl (by simp [y, (hsel z).resolve_left hz]))⟩ hall hQ (by
          intro f hf _ p _
          rcases hsel p with hp | hp
          · simpa [h2, eq_comm] using hf p (Or.inl (by simp [y, hp]))
          · simpa [h2] using hf (a p) (Or.inl (by simp [y, hp]))))
  obtain ⟨l₁, h₁, he₁⟩ := hw false
  obtain ⟨l₂, h₂, he₂⟩ := hw true
  refine ⟨l₀, l₁, l₂, h₀, h₁, h₂, ?_⟩
  intro c hc h0 ht
  let w := fun u => c (portCity r L u) (portCity r L (squareCaps a t u))
  let A := fun p => w (sidePort a t p false)
  let b := fun p => w (sidePort a t p true)
  have hn (x v : X) : 0 ≤ c x v := by linarith only [h0 x, hc x v, ht x v x]
  have hwc : portSum r L (squareCaps a t) c = ∑ p, (A p + b p) := sidePort_sum a t w
  refine le_trans (add_le_add (add_le_add (he₀ c hc h0 ht) (he₁ c hc h0 ht)) (he₂ c hc h0 ht)) ?_
  rw [hwc]
  simp only [← sum_add_distrib, sum_div, mul_sum, Bool.false_eq_true, if_false, if_true,
    Bool.xor_false, Bool.xor_true]
  apply sum_le_sum
  intro p _
  have hrow : (if h p then A p else 0) + (if y p then A p else 0) ≤ A p := by
    by_cases hp : p = z
    · subst p
      simp [h, y, hz]
    · simp [h, hp]
      split <;> simp [show 0 ≤ A p from hn _ _]
  have hb (v : Bool) (x : ℝ) : (if v then x else 0) + (if !v then x else 0) = x := by
    cases v <;> simp
  dsimp [A, b, w] at hrow
  dsimp [A, b, w]
  linarith only [hrow, hb (D p) (line c (L p)), hb (q p) (b p)]

#print axioms digon_tours

end RailBridge
