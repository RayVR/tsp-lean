import PathLawGlue
import RetargetPath

/-!
# Three-edge shore join for two parity states

Two connected parity states on `U` and `V` join across three cross edges into three even
connected multigraphs.
On each shore, one subset from `retarget_path` and its complement divide the internal edges
into two disjoint parts.
The shortest of the three tours obeys the three-graph bound.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

private def augmentEdges {W E : Type} (g : E → W × W) (A : Finset E) :
    E ⊕ A → W × W
  | .inl e => g e
  | .inr e => g e.1

private theorem augmentEdges_conn {W E : Type} {g : E → W × W} (A : Finset E)
    (hc : ∀ f : W → Bool, (∀ e, f (g e).1 = f (g e).2) → ∀ x y, f x = f y) :
    ∀ f : W → Bool, (∀ e, f (augmentEdges g A e).1 = f (augmentEdges g A e).2) →
      ∀ x y, f x = f y :=
  fun f hf => hc f fun e => hf (.inl e)

private theorem augmentEdges_sum {W E M : Type} [Fintype E] [AddCommMonoid M]
    (g : E → W × W) (A : Finset E) (w : W × W → M) :
    (∑ e, w (augmentEdges g A e)) = (∑ e, w (g e)) + ∑ e ∈ A, w (g e) := by
  rw [Fintype.sum_sum_type]
  simp only [augmentEdges]
  rw [sum_coe_sort A (fun e => w (g e))]

private theorem augmentEdges_parity {W E : Type} [Fintype E]
    {g : E → W × W} {A : Finset E} {u v w : W}
    (hg : ∀ f : W → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = f u + f v)
    (hA : ∀ f : W → ZMod 2, (∑ e ∈ A, (f (g e).1 + f (g e).2)) = f u + f w) :
    ∀ f : W → ZMod 2,
      (∑ e, (f (augmentEdges g A e).1 + f (augmentEdges g A e).2)) = f v + f w := by
  intro f
  rw [augmentEdges_sum g A (fun p => f p.1 + f p.2), hg f, hA f]
  calc
    f u + f v + (f u + f w) = (f u + f u) + (f v + f w) := by ac_rfl
    _ = f v + f w := by rw [zmod_two_double, zero_add]

private theorem augmentEdges_compl_parity {W E : Type} [Fintype E] [DecidableEq E]
    {g : E → W × W} {A : Finset E} {u w : W}
    (hA : ∀ f : W → ZMod 2, (∑ e ∈ A, (f (g e).1 + f (g e).2)) = f u + f w) :
    ∀ f : W → ZMod 2,
      (∑ e, (f (augmentEdges g Aᶜ e).1 + f (augmentEdges g Aᶜ e).2)) = f u + f w := by
  intro f
  rw [augmentEdges_sum g Aᶜ (fun p => f p.1 + f p.2),
    ← sum_add_sum_compl A (fun e => f (g e).1 + f (g e).2),
    add_assoc, zmod_two_double, add_zero, hA f]

/-- Join one connected parity state on `U` and one on `V` across three cross edges.
The endpoints on each shore can be the same vertex.
Three even connected multigraphs give a tour on `U ⊕ V`.
Its scaled cost `3 * pathCost` is not more than `4` times the internal cost plus `2` times
the three cross costs. -/
theorem glue_three_edges {U V EU EV : Type}
    [Fintype U] [Fintype V] [Fintype EU] [Fintype EV]
    (r : U ⊕ V)
    (gU : EU → U × U) (aU bU : U)
    (gV : EV → V × V) (aV bV : V)
    (heU : ∀ f : U → ZMod 2, (∑ e, (f (gU e).1 + f (gU e).2)) = f aU + f bU)
    (hcU : ∀ f : U → Bool, (∀ e, f (gU e).1 = f (gU e).2) → ∀ x y, f x = f y)
    (heV : ∀ f : V → ZMod 2, (∑ e, (f (gV e).1 + f (gV e).2)) = f aV + f bV)
    (hcV : ∀ f : V → Bool, (∀ e, f (gV e).1 = f (gV e).2) → ∀ x y, f x = f y)
    (a3 : U) (b0 : V)
    {c : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hsym : ∀ x y, c x y = c y x) (h0 : ∀ x, c x x = 0)
    (htri : ∀ x y z, c x z ≤ c x y + c y z) :
    ∃ l, TSPRealTours.IsTour r l ∧
      3 * TSPRealTours.pathCost c r l r ≤
        4 * ((∑ e, c (Sum.inl (gU e).1) (Sum.inl (gU e).2)) +
          (∑ e, c (Sum.inr (gV e).1) (Sum.inr (gV e).2))) +
        2 * (c (Sum.inl aU) (Sum.inr b0) +
          c (Sum.inl bU) (Sum.inr aV) +
          c (Sum.inl a3) (Sum.inr bV)) := by
  classical
  obtain ⟨R, hR⟩ := retarget_path gU aU a3 (fun f hf => hcU f hf aU a3)
  obtain ⟨S, hS⟩ := retarget_path gV bV b0 (fun f hf => hcV f hf bV b0)
  have heV_comm : ∀ f : V → ZMod 2, (∑ e, (f (gV e).1 + f (gV e).2)) = f bV + f aV :=
    fun f => (heV f).trans (add_comm _ _)
  have heVS : ∀ f : V → ZMod 2,
      (∑ e, (f (augmentEdges gV S e).1 + f (augmentEdges gV S e).2)) = f b0 + f aV :=
    fun f => (augmentEdges_parity heV_comm hS f).trans (add_comm _ _)
  have heVSc : ∀ f : V → ZMod 2,
      (∑ e, (f (augmentEdges gV Sᶜ e).1 + f (augmentEdges gV Sᶜ e).2)) = f b0 + f bV :=
    fun f => (augmentEdges_compl_parity hS f).trans (add_comm _ _)
  obtain ⟨l₁, hl₁, hcost₁⟩ := glue_parity_states r gU aU bU (augmentEdges gV S) b0 aV
    heU hcU heVS (augmentEdges_conn S hcV)
  obtain ⟨l₂, hl₂, hcost₂⟩ := glue_parity_states r (augmentEdges gU R) bU a3 gV aV bV
    (augmentEdges_parity heU hR) (augmentEdges_conn R hcU) heV hcV
  obtain ⟨l₃, hl₃, hcost₃⟩ := glue_parity_states r (augmentEdges gU Rᶜ) aU a3
    (augmentEdges gV Sᶜ) b0 bV
    (augmentEdges_compl_parity hR) (augmentEdges_conn Rᶜ hcU)
    heVSc (augmentEdges_conn Sᶜ hcV)
  have h1 := hcost₁ c hsym h0 htri
  have h2 := hcost₂ c hsym h0 htri
  have h3 := hcost₃ c hsym h0 htri
  rw [augmentEdges_sum gV S (fun p => c (Sum.inr p.1) (Sum.inr p.2))] at h1
  rw [augmentEdges_sum gU R (fun p => c (Sum.inl p.1) (Sum.inl p.2))] at h2
  rw [augmentEdges_sum gU Rᶜ (fun p => c (Sum.inl p.1) (Sum.inl p.2)),
    augmentEdges_sum gV Sᶜ (fun p => c (Sum.inr p.1) (Sum.inr p.2))] at h3
  have hRsum :
      (∑ e ∈ R, c (Sum.inl (gU e).1) (Sum.inl (gU e).2)) +
        (∑ e ∈ Rᶜ, c (Sum.inl (gU e).1) (Sum.inl (gU e).2)) =
      ∑ e, c (Sum.inl (gU e).1) (Sum.inl (gU e).2) :=
    sum_add_sum_compl R (fun e => c (Sum.inl (gU e).1) (Sum.inl (gU e).2))
  have hSsum :
      (∑ e ∈ S, c (Sum.inr (gV e).1) (Sum.inr (gV e).2)) +
        (∑ e ∈ Sᶜ, c (Sum.inr (gV e).1) (Sum.inr (gV e).2)) =
      ∑ e, c (Sum.inr (gV e).1) (Sum.inr (gV e).2) :=
    sum_add_sum_compl S (fun e => c (Sum.inr (gV e).1) (Sum.inr (gV e).2))
  by_cases h12 : TSPRealTours.pathCost c r l₁ r ≤ TSPRealTours.pathCost c r l₂ r
  · by_cases h13 : TSPRealTours.pathCost c r l₁ r ≤ TSPRealTours.pathCost c r l₃ r
    · exact ⟨l₁, hl₁, by linarith⟩
    · exact ⟨l₃, hl₃, by linarith⟩
  · by_cases h23 : TSPRealTours.pathCost c r l₂ r ≤ TSPRealTours.pathCost c r l₃ r
    · exact ⟨l₂, hl₂, by linarith⟩
    · exact ⟨l₃, hl₃, by linarith⟩

#print axioms glue_three_edges

end
end RailBridge
