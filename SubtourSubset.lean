import SplitPoint
import RelabelPoint

/-!
# Subtour point on a vertex subset

A subtour point on `W` gives a subtour point on each subset `S` that has two or more vertices.
It dominates the old pairs and keeps all denominators.
The same point gives the cost bound for each symmetric metric.
-/

namespace FractionalCuts

open Finset PairMeanCost

noncomputable section

/-- Keep only the vertices of `S` in a fractional metric instance. -/
theorem subtour_on_subset {W : Type} [Fintype W] [DecidableEq W]
    {x : W → W → ℝ} (hx : SubtourFeasible x) (S : Finset W) (hS : 2 ≤ S.card) :
    ∃ z : S → S → ℝ, SubtourFeasible z ∧
      (∀ i j : S, x i j ≤ z i j) ∧ (∀ d, NatScaled d x → NatScaled d z) ∧
      ∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
      (∀ a b d, c a d ≤ c a b + c b d) →
      objective (fun i j : S ↦ c i j) z ≤ objective c x := by
  suffices h : ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W]
      (x : W → W → ℝ), SubtourFeasible x →
      ∀ (S : Finset W), 2 ≤ S.card → Sᶜ.card = n →
      ∃ z : S → S → ℝ, SubtourFeasible z ∧
        (∀ i j : S, x i j ≤ z i j) ∧ (∀ d, NatScaled d x → NatScaled d z) ∧
        ∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        (∀ a b d, c a d ≤ c a b + c b d) →
        objective (fun i j : S ↦ c i j) z ≤ objective c x from
    h Sᶜ.card W x hx S hS rfl
  intro n
  induction n with
  | zero =>
    intro W _ _ x hx S _ hzero
    have hmem : ∀ w : W, w ∈ S := by
      intro w
      by_contra hw
      have hpos : 0 < Sᶜ.card := card_pos.mpr ⟨w, mem_compl.mpr hw⟩
      omega
    let e : S ≃ W := Equiv.subtypeUnivEquiv hmem
    refine ⟨fun i j : S ↦ x (e i) (e j), HalfCuts.subtourFeasible_relabel e hx,
      fun _ _ => le_rfl,fun _ hd i j => hd (e i) (e j),?_⟩
    intro c _ _
    exact le_of_eq (HalfCuts.objective_relabel e c x)
  | succ n ih =>
    intro W _ _ x hx S hS hcard
    have hpos : 0 < Sᶜ.card := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    have hvS : v ∉ S := mem_compl.mp hv
    let W' := {u : W // u ≠ v}
    let e : Option W' ≃ W := Equiv.optionSubtypeNe v
    let S' : Finset W' := Finset.univ.filter fun u : W' ↦ u.val ∈ S
    let eS : S ≃ S' :=
      { toFun := fun u ↦ ⟨⟨u.val, fun h ↦ hvS (h ▸ u.2)⟩, mem_filter.mpr ⟨mem_univ _, u.2⟩⟩
        invFun := fun u ↦ ⟨u.val.val, (mem_filter.mp u.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcardS' : S'.card = S.card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact (Fintype.card_congr eS).symm
    have hS' : 2 ≤ S'.card := by omega
    have htwo : 2 ≤ Fintype.card W' := hS'.trans (card_le_univ S')
    have hcardW' : Fintype.card W' + 1 = Fintype.card W := by
      rw [← Fintype.card_option, Fintype.card_congr e]
    have hcompl' : S'ᶜ.card = n := by
      have h1 := card_compl S
      have h2 := card_compl S'
      have h3 := card_le_univ S
      have h4 := card_le_univ S'
      omega
    obtain ⟨y, hy, hylo, hyd, hdel⟩ :=
      fractional_metric_deletion htwo (HalfCuts.subtourFeasible_relabel e hx)
    obtain ⟨z', hz', hzlo, hzd, hsub⟩ := ih W' y hy S' hS' hcompl'
    refine ⟨fun i j : S ↦ z' (eS i) (eS j), HalfCuts.subtourFeasible_relabel eS hz', ?_,?_,?_⟩
    · exact fun i j => (hylo (eS i) (eS j)).trans (hzlo (eS i) (eS j))
    · exact fun d hd i j => hzd d (hyd d (fun a b => hd (e a) (e b))) (eS i) (eS j)
    intro c hs ht
    have h1 : objective (fun i j : W' ↦ c i.val j.val) y ≤ objective c x := by
      have hprice := hdel (fun a b ↦ c (e a) (e b))
        (fun _ _ ↦ hs _ _) (fun _ _ _ ↦ ht _ _ _)
      rw [HalfCuts.objective_relabel] at hprice
      simpa [e, Equiv.optionSubtypeNe_some] using hprice
    have h2 : objective (fun i j : S' ↦ c i.val.val j.val.val) z' ≤
        objective (fun i j : W' ↦ c i.val j.val) y :=
      hsub (fun i j ↦ c i.val j.val) (fun _ _ ↦ hs _ _) (fun _ _ _ ↦ ht _ _ _)
    have h3 : objective (fun i j : S ↦ c i j) (fun i j : S ↦ z' (eS i) (eS j)) =
        objective (fun i j : S' ↦ c i.val.val j.val.val) z' :=
      HalfCuts.objective_relabel eS (fun i j : S' ↦ c i.val.val j.val.val) z'
    rw [h3]
    exact h2.trans h1

#print axioms subtour_on_subset

end

end FractionalCuts
