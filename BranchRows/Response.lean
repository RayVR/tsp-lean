import PriceSplice

/-!
# Price replies from four mixtures

One mixture omits each root state. A minimum row for each state defines the root price.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem even_switch_four : ∀ (q : Fin 4 → Bool) (c : Bool), Even (∑ i, (q i).toNat) →
    Even (∑ i, (q i ^^ c).toNat) := by decide

omit [Fintype V] in
private theorem parity_flip_of_prices {g : E → V × V}
    {C : V → (E → Bool) → ℝ} (hC : ∀ v, StarPrice (star g v) (C v))
    {x : E → Bool} (hx : Parity g x) (b : Bool) :
    Parity g (fun d => x d ^^ b) := by
  intro v
  obtain ⟨e, he, hs, _z, _hz, _hread⟩ := hC v
  have hv := hx v
  rw [← hs, sum_image he.injOn] at hv ⊢
  exact even_switch_four (x ∘ e) b hv

/-- Four omitted-state mixtures give one price reply at the root. -/
theorem reply_of_mixtures {g : E → V × V} {u : V} {w : E → ℝ}
    {C : V → (E → Bool) → ℝ} (hC : ∀ v, StarPrice (star g v) (C v))
    {a : Fin 4 → E} (ha : Function.Injective a) (hs : univ.image a = star g u)
    (h : ∀ k : Fin 4, ∃ (I : Type) (_ : Fintype I) (p : I → ℝ)
      (x : I → E → Bool) (H : I → Finset E),
      (∀ i, 0 ≤ p i) ∧
      (∑ i, p i) = 1 ∧
      (∀ i, Parity g (x i)) ∧
      (∀ i b, Away g u (color (x i) b ∪ H i)) ∧
      (∀ z : Fin 4 → ℝ, (∑ i, p i * z (cutState (x i ∘ a))) =
        (∑ j, if j = k then 0 else z j) / 3) ∧
      (∑ i, p i * (6 * (∑ d ∈ H i, w d) + ∑ v, C v (x i))) ≤ ∑ d, w d) :
    PriceReply g u w C := by
  choose I hI p x H hp ht hx haway hstate hcost using h
  letI (k : Fin 4) : Fintype (I k) := hI k
  let rowCost (k : Fin 4) (i : I k) :=
    6 * (∑ d ∈ H k i, w d) + (∑ v, C v (x k i)) - ∑ d, w d
  let state (t : Sigma I) := cutState (x t.1 t.2 ∘ a)
  let cost (t : Sigma I) := rowCost t.1 t.2
  have hmin (j : Fin 4) : ∃ t : Sigma I, state t = j ∧
      ∀ k i, state ⟨k, i⟩ = j → cost t ≤ cost ⟨k, i⟩ := by
    let k : Fin 4 := if j = 0 then 1 else 0
    have hne : j ≠ k := by unfold k; split <;> simp [*]
    let rows := univ.filter fun t : Sigma I => state t = j
    have hn : rows.Nonempty := by
      have hz := hstate k (fun q => if j = q then 1 else 0)
      have hi (q : Fin 4) :
          (if q = k then (0 : ℝ) else if j = q then 1 else 0) =
            if j = q then 1 else 0 := by
        by_cases hq : q = k
        · simp [hq, hne]
        · simp [hq]
      have hpos : (∑ i, p k i * if j = cutState (x k i ∘ a) then 1 else 0) ≠ 0 := by
        rw [hz]
        simp only [hi]
        simp
      obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hpos
      have hji : j = cutState (x k i ∘ a) := by
        by_contra hh
        simp [hh] at hi
      exact ⟨⟨k, i⟩, mem_filter.mpr ⟨mem_univ _, hji.symm⟩⟩
    obtain ⟨t, ht', hbest⟩ := exists_min_image rows cost hn
    exact ⟨t, (mem_filter.mp ht').2, fun k i hi =>
      hbest ⟨k, i⟩ (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩
  choose t ht' hbest using hmin
  let z (j : Fin 4) := cost (t j)
  have hz : PriceBound z := PriceBound.of_omissions (by
    intro k
    have havg : (∑ i, p k i * z (state ⟨k, i⟩)) ≤
        ∑ i, p k i * cost ⟨k, i⟩ :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (hbest (state ⟨k, i⟩) k i rfl) (hp k i)
    have hc0 : (∑ i, p k i * cost ⟨k, i⟩) ≤ 0 := by
      change (∑ i, p k i * rowCost k i) ≤ 0
      simp only [rowCost, mul_sub, sum_sub_distrib, ← sum_mul, ht k, one_mul]
      linarith only [hcost k]
    have hs' := hstate k z
    change (∑ j, if j = k then 0 else z j) ≤ 0
    have hthird : (∑ j, if j = k then 0 else z j) / 3 ≤ 0 := by
      rw [← hs']
      exact havg.trans hc0
    linarith)
  refine ⟨fun y => z (cutState (y ∘ a)),
    ⟨a, ha, hs, z, hz, fun _ => rfl⟩, ?_⟩
  intro y hy
  let s := cutState (y ∘ a)
  have hxroot := hx (t s).1 (t s).2 u
  rw [← hs, sum_image ha.injOn] at hy hxroot
  obtain ⟨b, hb⟩ := state_flip (x (t s).1 (t s).2 ∘ a) (y ∘ a)
    hxroot hy (ht' s)
  let Y := fun d => x (t s).1 (t s).2 d ^^ b
  refine ⟨Y, H (t s).1 (t s).2,
    parity_flip_of_prices hC (hx (t s).1 (t s).2) b, ?_, ?_, ?_⟩
  · intro d hd
    rw [← hs] at hd
    obtain ⟨i, _, rfl⟩ := mem_image.mp hd
    exact hb i
  · intro c
    have heq : color Y c = color (x (t s).1 (t s).2) (c ^^ b) := by
      ext d
      simp only [color, mem_filter, mem_univ, true_and, Y]
      cases b <;> cases c <;> cases x (t s).1 (t s).2 d <;> decide
    rw [heq]
    exact haway (t s).1 (t s).2 _
  · have heq (v : V) : C v Y = C v (x (t s).1 (t s).2) := by
      obtain ⟨q, _, _, qz, _, hq⟩ := hC v
      rw [hq, hq, show cutState (Y ∘ q) =
        cutState (x (t s).1 (t s).2 ∘ q) from cutState_flip _ b]
    simp_rw [heq]
    change 6 * (∑ d ∈ H (t s).1 (t s).2, w d) +
        (∑ v, C v (x (t s).1 (t s).2)) ≤ (∑ d, w d) + z s
    change _ ≤ (∑ d, w d) + cost (t s)
    dsimp [cost, rowCost]
    exact le_of_eq (by ring)

#print axioms reply_of_mixtures
end
end RailBridge.Paired
