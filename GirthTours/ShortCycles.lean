import GirthTours.Cover

/-!
# Two bounds with no girth condition on the full graph

The first bound requires a cover of the cycles of length
at most six. The second allows a higher degree in the cover
if it meets longer cycles.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

variable {R P X : Finset E} {b m t : ℕ}

open TSPRealTours FractionalCuts

variable [Nontrivial V]

theorem cover_six
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hb : ∀ v, (R ∩ border g {v}).card ≤ b)
    (hg : Girth (fun e : {e // e ∉ R} => g e) 7)
    (hdeg : 46*b+1 ≤ d) (hd' : 5 ≤ d) (hk : 16*K ≤ (d-b)^2)
    (hx : Layers.Expands g K)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f)
    (o : V) :
    SubtourFeasible (graphPoint (2*d) g) ∧
    ∃ a : Fin 6 × Fin d → List V, (∀ i, IsTour o (a i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ i, pathCost c o (a i) o) / ((6 : ℝ) * d) ≤
        (4 / 3) * objective c (graphPoint (2*d) g) := by
  let t := 7*(d-1) - 4*b
  have ht : 2*t + 2*7 + 7*b ≤ 2*d*7 := by unfold t; omega
  have ht' : 0 < t := by unfold t; omega
  have he : 2*t ≤ 16*(d-b) := by unfold t; omega
  have hK : K * (2*t) ≤ (d-b)^3 := by
    calc
      _ ≤ K * (16*(d-b)) := Nat.mul_le_mul_left K he
      _ = 16*K * (d-b) := by ring
      _ ≤ (d-b)^2 * (d-b) := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  have ht₁ : t + 4*b = 7*(d-1) := by unfold t; omega
  have ht₂ : 6*((d-1)*d+t*b) ≤ t*d := by
    have h₁ := Nat.mul_le_mul_right d (show 46*b ≤ d-1 by omega)
    have h₂ := Nat.mul_le_mul_right b (show t ≤ 7*d by omega)
    nlinarith only [h₁,h₂,congrArg (fun x => x*d) ht₁]
  have h := sparse_tours hl hd hb hg (by decide) (by omega) ht
    (show 2*3 < 7 by decide) (hK.trans (Nat.le_add_right _ _)) hx (by omega) (by omega)
    ht' (by decide) ht₂ hc o
  simpa only [Nat.cast_ofNat,show (1 + 2 / 6 : ℝ) = 4 / 3 by norm_num] using h

#print axioms cover_six

theorem longer_cover
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hb : ∀ v, (R ∩ border g {v}).card ≤ b)
    (hg : Girth (fun e : {e // e ∉ R} => g e) (2*L+1))
    (hL : 2 ≤ L) (hd' : 2*L ≤ d) (hdeg : 2*L*b ≤ d)
    (hk : K * (4*L*(d-1)) ≤ (d-b)^L)
    (hx : Layers.Expands g K)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f)
    (o : V) :
    SubtourFeasible (graphPoint (2*d) g) ∧
    ∃ a : Fin L × Fin d → List V, (∀ i, IsTour o (a i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ i, pathCost c o (a i) o) / ((L : ℝ) * d) ≤
        (1 + 2 / (L : ℝ)) * objective c (graphPoint (2*d) g) := by
  let t := 2*L*(d-1)
  have hd₁ : d-1+1 = d := by omega
  have hb' : 2*L+1+b ≤ d+2 := by
    by_cases hz : b = 0
    · omega
    have ha : (1:ℤ) ≤ b := by omega
    have hh : (1:ℤ) ≤ 2*L := by omega
    zify at hdeg ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hh)]
  have ht : 2*t + 2*(2*L+1) + (2*L+1)*b ≤ 2*d*(2*L+1) := by
    unfold t
    nlinarith only [congrArg (fun x => 4*L*x) hd₁,hdeg,show b + 2 ≤ d by omega]
  have ht' : 0 < t := by
    unfold t
    have : 0 < d-1 := by omega
    positivity
  have ht₂ : L * ((d-1) * d + t * b) ≤ t * d := by
    unfold t
    nlinarith only [Nat.mul_le_mul_left (L*(d-1)) hdeg]
  rw [show 4*L*(d-1) = 2*t by unfold t; ring] at hk
  exact sparse_tours hl hd hb hg (by omega) (by omega) ht
    (show 2*L < 2*L+1 by omega) (hk.trans (Nat.le_add_right _ _)) hx hb' (by omega)
    ht' (by omega) ht₂ hc o

#print axioms longer_cover

end
end RailBridge.GirthTours
