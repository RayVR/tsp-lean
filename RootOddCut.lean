import SwitchDistance
import FreeCorrection
import WeakGap
import LiveRoot

/-!
# Odd cut tests for the comparison

Prescribe a set of changes. The root must use all its edges or
none. Allow further changes in a disjoint set. A bound on the
tree costs of two fixed sets controls every permitted completion.
If this bound is small, an odd cut prevents even completion.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V W E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {G : E → W × W} {u : V}
    {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {δ ρ l : ℝ} {e f : E} {R T : Finset E} {B : Finset V}

omit [Fintype V] [DecidableEq V] in
private theorem completion_fee (hall : Connected G univ) {A : Finset E}
    (hR : R ⊆ A) (hT : A ⊆ R ∪ T) (b : Bool) :
    fee G w (R ∪ T) + fee G w Rᶜ ≤
      ∑ i, fee G w (color (fun d => decide (d ∈ A) ^^ b) i) := by
  have h₁ : fee G w (R ∪ T) ≤ fee G w A :=
    fee_of_links hall (fun _ h d hd => h d (hT hd))
  have h₂ : fee G w Rᶜ ≤ fee G w Aᶜ :=
    fee_of_links hall (fun _ h d hd => h d (mem_compl.mpr fun hr => mem_compl.mp hd (hR hr)))
  have hcol (a) : color (fun d => decide (d ∈ A) ^^ b) a =
      if a = b then Aᶜ else A := by
    ext d
    cases b <;> cases a <;> simp [color]
  simp only [Fintype.sum_bool,hcol]
  cases b
  · simpa using add_le_add h₁ h₂
  simpa [add_comm] using add_le_add h₁ h₂

/-- Prescribe different bits on the comparison and equal bits at
the root. If the budget is too small, some cut avoids T and has
an odd number of edges in R. -/
theorem TestFloor.comparison_cut
    (h : TestFloor g u r s w (fun y => (∑ v, C v y) + l * (2 - 3 * diff (y e) (y f))) δ)
    (hall : Connected G univ) (ha : ∀ D, Connected G D ↔ Away g u D)
    (P : PairCharges g u C) (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    {m : V → Fin 3} (hm : ∀ v j, j ≠ m v → P.a v j ≤ 0)
    (hd : Disjoint R T) (ho : ∀ j, r j ∉ T ∧ (r j ∈ R ↔ e ∈ R))
    (he : e ∉ T) (hf : f ∉ T) (hef : ¬ (e ∈ R ↔ f ∈ R))
    (hcost : 4 * (fee G w ∅ - (fee G w (R ∪ T) + fee G w Rᶜ)) +
      (∑ v ∈ B, max 0 (P.a v (m v))) < δ) :
    ∃ U : Finset (V × Bool), T ∩ border (P.split m B) U = ∅ ∧
      Odd (R ∩ border (P.split m B) U).card := by
  by_contra! hn
  obtain ⟨A,hR,hT,hA⟩ := free_correction R T hd (g := P.split m B)
    (fun U hu => Nat.not_odd_iff_even.mp (hn U hu))
  obtain ⟨_,hY,hm'⟩ := P.split_even hA
  let Y d := decide (d ∈ A) ^^ decide (e ∈ R)
  have heq (d) (hd : d ∉ T) : d ∈ A ↔ d ∈ R :=
    ⟨fun h => (mem_union.mp (hT h)).resolve_right hd,fun h => hR h⟩
  have hroot (j) : Y (r j) = false := by simp [Y,heq _ (ho j).1,(ho j).2]
  have hdiff : Y e ≠ Y f := by
    simp [Y,heq _ he,heq _ hf]
    tauto
  have hb := h.switch_tree hall ha P hp hg hr hi (hY.flip hg _) hroot hdiff
    (fun v => ⟨m v,fun j hj _ => hm v j hj⟩)
  have hprice := P.change_cap (Y := Y) (B := B) hm (fun v hv => by simp [Y,hm' v hv])
  have hc := completion_fee (w := w) hall hR hT (decide (e ∈ R))
  unfold Y at hprice
  linarith only [hprice,hcost,hc,hb]

/-- When the price is too small, the permitted edges cannot pair
the four root contacts. The obstructing cut contains one or three
root edges. The compared interior edge can have any price. -/
theorem BalancedTest.root_odd_cut
    (h : BalancedTest g u r s w (fun y => (∑ v, C v y) + l * (2 - 3 * diff (y e) (y f))) ρ p x H)
    (P : PairCharges g u C) (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (he : e ∈ star g u) (hf : f ∉ star g u) (o : Rest u)
    {m : V → Fin 3} (hm : ∀ v j, j ≠ m v → P.a v j ≤ 0)
    (hd : Disjoint (star g u) T) (ht : f ∉ T)
    (hc : 4 * (∑ d ∈ T, w d) + (∑ v ∈ B, max 0 (P.a v (m v))) < 6 * ρ - 1) :
    ∃ U : Finset (V × Bool), T ∩ border (P.split m B) U = ∅ ∧
      Odd (star g u ∩ border (P.split m B) U).card := by
  let G := interior (rootGraph u g) o
  have hall : Connected G univ := interior_connected (root_quartic u hg) o
  have ha (D) : Connected G D ↔ Away g u D :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  have hroot (j) : r j ∈ star g u := hi ▸ mem_image_of_mem r (mem_univ j)
  refine h.floor.comparison_cut hall ha P hp hg hr hi hm hd
    (fun j => ⟨disjoint_left.mp hd (hroot j),iff_of_true (hroot j) he⟩)
    (disjoint_left.mp hd he) ht (by simp [he,hf]) ?_
  have htree := fee_purchase hall h.prices.1 ∅ (star g u ∪ T)
  rw [empty_union,sum_union hd,sum_eq_zero (s := star g u) h.root_free] at htree
  obtain ⟨D,_,hD⟩ := fee_attained (w := w) (X := (star g u)ᶜ) hall
  have hnonneg : 0 ≤ fee G w (star g u)ᶜ := hD.symm ▸ sum_nonneg fun d _ => h.prices.1 d
  unfold G at hnonneg htree
  linarith only [htree,hnonneg,hc]

#print axioms TestFloor.comparison_cut
#print axioms BalancedTest.root_odd_cut

end
end RailBridge.Paired
