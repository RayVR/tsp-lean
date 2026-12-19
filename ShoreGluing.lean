import ShoreTriple
import ShoreAverage

/-!
# Four-thirds shore connection for two parity laws

This file connects two laws of connected parity graphs on `U` and `V`.
The row sums and column sums of a nonnegative table `x` are equal to `expectedEndpoint` on `U` and `V`.
The proof uses `glue_three_edges` and `shore_average` with no density condition on `x`.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

/-- Connect two parity laws on `U` and `V` across a nonnegative table `x`.
Each row sum of `x` is equal to `expectedEndpoint p aU bU u`.
Each column sum of `x` is equal to `expectedEndpoint q aV bV v`.
The tour cost is not more than `4 / 3` of the internal cost sum plus the cross sum. -/
theorem path_law_glue_sharp {U V : Type} {I J : Type*}
    {EU : I → Type} {EV : J → Type}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J] [∀ i, Fintype (EU i)] [∀ j, Fintype (EV j)]
    (r : U ⊕ V) {x : (U ⊕ V) → (U ⊕ V) → ℝ} (hx_sym : ∀ a b, x a b = x b a)
    (p : I → ℝ) (gU : ∀ i, EU i → U × U) (aU bU : I → U)
    (q : J → ℝ) (gV : ∀ j, EV j → V × V) (aV bV : J → V)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (heU : ∀ i, 0 < p i → ∀ f : U → ZMod 2,
      (∑ e, (f (gU i e).1 + f (gU i e).2)) = f (aU i) + f (bU i))
    (hcU : ∀ i, 0 < p i → ∀ f : U → Bool,
      (∀ e, f (gU i e).1 = f (gU i e).2) → ∀ x y, f x = f y)
    (heV : ∀ j, 0 < q j → ∀ f : V → ZMod 2,
      (∑ e, (f (gV j e).1 + f (gV j e).2)) = f (aV j) + f (bV j))
    (hcV : ∀ j, 0 < q j → ∀ f : V → Bool,
      (∀ e, f (gV j e).1 = f (gV j e).2) → ∀ x y, f x = f y)
    (hxn : ∀ u v, 0 ≤ x u v)
    (hrows : ∀ u : U, (∑ v : V, x (Sum.inl u) (Sum.inr v)) = expectedEndpoint p aU bU u)
    (hcols : ∀ v : V, (∑ u : U, x (Sum.inl u) (Sum.inr v)) = expectedEndpoint q aV bV v)
    {c : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hsym : ∀ a b, c a b = c b a) (h0 : ∀ a, c a a = 0)
    (htri : ∀ a b d, c a d ≤ c a b + c b d) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) *
          ((∑ i, p i * ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)) +
            (∑ j, q j * ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2))) +
        ∑ u : U, ∑ v : V, x (Sum.inl u) (Sum.inr v) * c (Sum.inl u) (Sum.inr v) := by
  classical
  have _ := hx_sym
  let P : I → ℝ := fun i => ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)
  let Q : J → ℝ := fun j => ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2)
  have hex_i : ∃ i : I, 0 < p i := by
    by_contra h
    push_neg at h
    have hzero : ∑ i, p i = 0 := sum_eq_zero fun i _ => le_antisymm (h i) (hp0 i)
    linarith
  have hex_j : ∃ j : J, 0 < q j := by
    by_contra h
    push_neg at h
    have hzero : ∑ j, q j = 0 := sum_eq_zero fun j _ => le_antisymm (h j) (hq0 j)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i
  obtain ⟨j₀, hj₀⟩ := hex_j
  let endU₁ : I → Bool → U := fun i o => if o then bU i else aU i
  let endU₂ : I → Bool → U := fun i o => if o then aU i else bU i
  let endV₁ : J → Bool → V := fun j o => if o then bV j else aV j
  let endV₂ : J → Bool → V := fun j o => if o then aV j else bV j
  let S : Finset (((I × Bool) × (J × Bool)) × (U × V)) :=
    univ.filter fun t => 0 < p t.1.1.1 ∧ 0 < q t.1.2.1
  have hS_ne : S.Nonempty :=
    ⟨⟨⟨⟨i₀, false⟩, ⟨j₀, false⟩⟩, ⟨aU i₀, aV j₀⟩⟩, mem_filter.mpr ⟨mem_univ _, hi₀, hj₀⟩⟩
  have hcfg : ∀ t : { t // t ∈ S },
      ∃ l, TSPRealTours.IsTour r l ∧
        3 * TSPRealTours.pathCost c r l r ≤
          4 * (P t.1.1.1.1 + Q t.1.1.2.1) +
            2 * (c (Sum.inl (endU₁ t.1.1.1.1 t.1.1.1.2)) (Sum.inr t.1.2.2) +
              c (Sum.inl (endU₂ t.1.1.1.1 t.1.1.1.2)) (Sum.inr (endV₁ t.1.1.2.1 t.1.1.2.2)) +
              c (Sum.inl t.1.2.1) (Sum.inr (endV₂ t.1.1.2.1 t.1.1.2.2))) := by
    rintro ⟨⟨⟨⟨i, oU⟩, ⟨j, oV⟩⟩, ⟨u₃, v₀⟩⟩, ht⟩
    obtain ⟨-, hp, hq⟩ := mem_filter.mp ht
    have heU' : ∀ f : U → ZMod 2,
        (∑ e, (f (gU i e).1 + f (gU i e).2)) = f (endU₁ i oU) + f (endU₂ i oU) := by
      cases oU
      · exact heU i hp
      · exact fun f => (heU i hp f).trans (add_comm _ _)
    have heV' : ∀ f : V → ZMod 2,
        (∑ e, (f (gV j e).1 + f (gV j e).2)) = f (endV₁ j oV) + f (endV₂ j oV) := by
      cases oV
      · exact heV j hq
      · exact fun f => (heV j hq f).trans (add_comm _ _)
    exact glue_three_edges r (gU i) (endU₁ i oU) (endU₂ i oU)
      (gV j) (endV₁ j oV) (endV₂ j oV)
      heU' (hcU i hp) heV' (hcV j hq) u₃ v₀ hsym h0 htri
  choose tourOf htour_is htour_cost using hcfg
  obtain ⟨tMin, -, htMin⟩ :=
    exists_min_image S.attach (fun t => TSPRealTours.pathCost c r (tourOf t) r)
      (attach_nonempty_iff.mpr hS_ne)
  let L : ℝ := TSPRealTours.pathCost c r (tourOf tMin) r
  have hbound : ∀ i j, 0 < p i → 0 < q j →
      ∀ u₁ u₂ v₁ v₂,
        ((u₁ = aU i ∧ u₂ = bU i) ∨ (u₁ = bU i ∧ u₂ = aU i)) →
        ((v₁ = aV j ∧ v₂ = bV j) ∨ (v₁ = bV j ∧ v₂ = aV j)) →
        ∀ u₃ v₀,
          3 * L ≤ 4 * (P i + Q j) +
            2 * (c (Sum.inl u₁) (Sum.inr v₀) +
              c (Sum.inl u₂) (Sum.inr v₁) +
              c (Sum.inl u₃) (Sum.inr v₂)) := by
    intro i j hp hq u₁ u₂ v₁ v₂ hu hv u₃ v₀
    have hrun (oU oV : Bool)
        (hU₁ : endU₁ i oU = u₁) (hU₂ : endU₂ i oU = u₂)
        (hV₁ : endV₁ j oV = v₁) (hV₂ : endV₂ j oV = v₂) :
        3 * L ≤ 4 * (P i + Q j) +
          2 * (c (Sum.inl u₁) (Sum.inr v₀) +
            c (Sum.inl u₂) (Sum.inr v₁) +
            c (Sum.inl u₃) (Sum.inr v₂)) := by
      let t : { t // t ∈ S } :=
        ⟨⟨⟨⟨i, oU⟩, ⟨j, oV⟩⟩, ⟨u₃, v₀⟩⟩, mem_filter.mpr ⟨mem_univ _, hp, hq⟩⟩
      have hmin : L ≤ TSPRealTours.pathCost c r (tourOf t) r := htMin t (mem_attach S t)
      have hcost := htour_cost t
      dsimp only [t] at hcost
      rw [hU₁, hU₂, hV₁, hV₂] at hcost
      linarith
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hrun false false rfl rfl rfl rfl
    · exact hrun false true rfl rfl rfl rfl
    · exact hrun true false rfl rfl rfl rfl
    · exact hrun true true rfl rfl rfl rfl
  have hL : L ≤ (4 / 3 : ℝ) * ((∑ i, p i * P i) + (∑ j, q j * Q j)) +
      ∑ u : U, ∑ v : V, x (Sum.inl u) (Sum.inr v) * c (Sum.inl u) (Sum.inr v) :=
    shore_average p q P Q aU bU aV bV
      (fun u v => x (Sum.inl u) (Sum.inr v))
      (fun u v => c (Sum.inl u) (Sum.inr v))
      L hp0 hp1 hq0 hq1
      (fun u v => hxn (Sum.inl u) (Sum.inr v))
      hrows hcols hbound
  exact ⟨tourOf tMin, htour_is tMin, hL⟩

/-- Connect two parity laws on `U` and `V` for the `4 / 3` tour limit.
The tour cost is not more than `4 / 3` of the objective minus `1 / 3` of the cross sum. -/
theorem path_law_glue_four_thirds {U V : Type} {I J : Type*}
    {EU : I → Type} {EV : J → Type}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J] [∀ i, Fintype (EU i)] [∀ j, Fintype (EV j)]
    (r : U ⊕ V) {x : (U ⊕ V) → (U ⊕ V) → ℝ} (hx_sym : ∀ a b, x a b = x b a)
    (p : I → ℝ) (gU : ∀ i, EU i → U × U) (aU bU : I → U)
    (q : J → ℝ) (gV : ∀ j, EV j → V × V) (aV bV : J → V)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (heU : ∀ i, 0 < p i → ∀ f : U → ZMod 2,
      (∑ e, (f (gU i e).1 + f (gU i e).2)) = f (aU i) + f (bU i))
    (hcU : ∀ i, 0 < p i → ∀ f : U → Bool,
      (∀ e, f (gU i e).1 = f (gU i e).2) → ∀ x y, f x = f y)
    (heV : ∀ j, 0 < q j → ∀ f : V → ZMod 2,
      (∑ e, (f (gV j e).1 + f (gV j e).2)) = f (aV j) + f (bV j))
    (hcV : ∀ j, 0 < q j → ∀ f : V → Bool,
      (∀ e, f (gV j e).1 = f (gV j e).2) → ∀ x y, f x = f y)
    (hxn : ∀ u v, 0 ≤ x u v)
    (hrows : ∀ u : U, (∑ v : V, x (Sum.inl u) (Sum.inr v)) = expectedEndpoint p aU bU u)
    (hcols : ∀ v : V, (∑ u : U, x (Sum.inl u) (Sum.inr v)) = expectedEndpoint q aV bV v)
    {c : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hsym : ∀ a b, c a b = c b a) (h0 : ∀ a, c a a = 0)
    (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (hU : (∑ i, p i * ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)) ≤
      FractionalCuts.objective (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂))
        (fun u₁ u₂ => x (Sum.inl u₁) (Sum.inl u₂)))
    (hV : (∑ j, q j * ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2)) ≤
      FractionalCuts.objective (fun v₁ v₂ => c (Sum.inr v₁) (Sum.inr v₂))
        (fun v₁ v₂ => x (Sum.inr v₁) (Sum.inr v₂))) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) * FractionalCuts.objective c x -
        (1 / 3 : ℝ) * ∑ u : U, ∑ v : V, x (Sum.inl u) (Sum.inr v) * c (Sum.inl u) (Sum.inr v) := by
  obtain ⟨l, hl, hsharp⟩ :=
    path_law_glue_sharp r hx_sym p gU aU bU q gV aV bV
      hp0 hp1 hq0 hq1 heU hcU heV hcV hxn hrows hcols hsym h0 htri
  have hcross :
      (∑ u : U, ∑ v : V, c (Sum.inl u) (Sum.inr v) * x (Sum.inl u) (Sum.inr v)) =
        ∑ u : U, ∑ v : V, x (Sum.inl u) (Sum.inr v) * c (Sum.inl u) (Sum.inr v) :=
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_comm _ _
  refine ⟨l, hl, ?_⟩
  rw [objective_sum hsym hx_sym, hcross]
  linarith [hsharp, hU, hV]

#print axioms path_law_glue_sharp
#print axioms path_law_glue_four_thirds

end
end RailBridge
