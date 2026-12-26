import BinaryTransport

/-!
# The tour optimum as one binary length

The input at a nonroot city is its coordinate vector. The input at the
root balances the sum. Each coordinate then asks for a path to the root.
The first bit enforces even degree.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open TSPRealTours
variable {V I J : Type} [Fintype V] [DecidableEq V] {c : V → V → ℝ}

/-- Each column has its odd vertices at the root and its own city. -/
def demand (r v i : V) : 𝔽 := (if v = i then 1 else 0) + (if v = r then 1 else 0)

theorem demand_zero (r : V) : ∑ v, demand r v = 0 := by
  funext i
  simp [sum_apply,demand,sum_add_distrib,CharTwo.add_self_eq_zero]

/-- The column responses determine the label up to a constant. -/
theorem demand_test (r i : V) (f : V → 𝔽) :
    (∑ v, f v * demand r v i) = f i + f r := by
  simp [demand,mul_add,mul_ite,sum_add_distrib]

/-- The target is the demand matrix with a zero parity column. -/
def target (r : V) : Option V × V → 𝔽 := ∑ v, (block V v).linear (demand r v)

theorem target_value (r v : V) (i : Option V) :
    target r (i,v) = i.elim 0 (demand r v) := by
  rw [target,sum_apply]
  change (∑ u, if v = u then i.elim 0 (demand r u) else 0) = _
  simp

private theorem connected {r : V} {E : Type} [Fintype E] {g : E → V × V}
    {t : E → V → 𝔽}
    (h : ∀ i : V, ∀ f : V → 𝔽, (∑ e, (f (g e).1 + f (g e).2) * t e i) =
      ∑ v, f v * demand r v i) (f : V → Bool)
    (hf : ∀ e, f (g e).1 = f (g e).2) (i j : V) : f i = f j := by
  let q (v) : 𝔽 := if f v then 1 else 0
  have he (v : V) : q v = q r := by
    have hx := h v q
    rw [demand_test] at hx
    have hz (e : E) : q (g e).1 = q (g e).2 := by simp [q,hf e]
    simp only [hz,CharTwo.add_self_eq_zero,zero_mul,sum_const_zero] at hx
    exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add,hx.symm])
  have hi := (he i).trans (he j).symm
  unfold q at hi
  cases h₁ : f i <;> cases h₂ : f j <;> simp_all

variable [Nontrivial V]

/-- One seminorm has target length equal to the minimum tour cost. -/
theorem exact_length (r : V) (hs : ∀ u v, c u v = c v u) (hz : ∀ u, c u u = 0)
    (hn : ∀ u v, 0 ≤ c u v) (ht : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ L : AddGroupSeminorm (Option V × V → 𝔽), Short c L (block V) ∧
      ∃ l : List V, IsTour r l ∧ pathCost c r l r = L (target r) := by
  classical
  obtain ⟨L,hL,h⟩ := block_length r hn V
  obtain ⟨E,hE,g,t,hb,hc⟩ := h _ (demand_zero r)
  have he (f : V → 𝔽) : (∑ e, (f (g e).1 + f (g e).2)) = 0 := by
    simpa using hb none f
  obtain ⟨l,hl,hcost⟩ := parity_tour r g he
    (connected (r := r) (t := t) (fun i => hb (some i)))
  exact ⟨L,hL,l,hl,le_antisymm ((hcost c hs hz ht).trans_eq hc)
    (hL.tour (demand_zero r) hl)⟩

/-- An upper bound on the target for all short block maps gives a tour. -/
theorem tour_iff_lengths (r : V) (hs : ∀ u v, c u v = c v u) (hz : ∀ u, c u u = 0)
    (hn : ∀ u v, 0 ≤ c u v) (ht : ∀ u v w, c u w ≤ c u v + c v w) (B : ℝ) :
    (∃ l, IsTour r l ∧ pathCost c r l r ≤ B) ↔
    ∀ L : AddGroupSeminorm (Option V × V → 𝔽), Short c L (block V) → L (target r) ≤ B := by
  constructor
  · rintro ⟨l,hl,hc⟩ L hL
    exact (hL.tour (demand_zero r) hl).trans hc
  intro h
  obtain ⟨L,hL,l,hl,he⟩ := exact_length r hs hz hn ht
  exact ⟨l,hl,he.le.trans (h L hL)⟩

#print axioms exact_length
#print axioms tour_iff_lengths

end
end RailBridge.Transport
