import ParityTour

/-!
# Metric tour lift from port edges on legs

An even, connected table of port edges gives a metric tour on the full vertex set.
Each external edge connects two endpoints in their legs.
Each endpoint attaches an internal path from `⊥` to that endpoint.
Each leg with no `true` incidence adds two copies of a connected edge family.
-/

namespace RailBridge

open Finset TSPRealTours

noncomputable section

/-- Give a metric tour on `Σ i, W i` from an even, connected table `g` of port edges on `I`.
Each external edge `e` connects `⟨(g e).1.1, U e⟩` to `⟨(g e).2.1, V e⟩`.
Each endpoint attaches an edge family `p₁ e` or `p₂ e` with parity from `⊥` to `U e` or `V e`.
When a port is `true`, that edge family connects its leg.
When a leg has no `true` incidence, two copies of `floor i` connect that leg. -/
theorem port_lift_edges {I E : Type} {W : I → Type}
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (W i)] [∀ i, Bot (W i)] [Nontrivial (Σ i, W i)]
    [Fintype E]
    (r : Σ i, W i)
    (g : E → (I × Bool) × (I × Bool))
    (U : ∀ e : E, W (g e).1.1)
    (V : ∀ e : E, W (g e).2.1)
    (p₁ : ∀ e : E, W (g e).1.1 → W (g e).1.1 × W (g e).1.1)
    (p₂ : ∀ e : E, W (g e).2.1 → W (g e).2.1 × W (g e).2.1)
    (floor : ∀ i : I, W i → W i × W i)
    (hEven : ∀ f : I → ZMod 2, (∑ e : E, (f (g e).1.1 + f (g e).2.1)) = 0)
    (hConn : ∀ f : I → Bool,
      (∀ e : E, f (g e).1.1 = f (g e).2.1) → ∀ i j : I, f i = f j)
    (hp₁_par : ∀ e : E, ∀ f : W (g e).1.1 → ZMod 2,
      (∑ w : W (g e).1.1, (f (p₁ e w).1 + f (p₁ e w).2)) = f ⊥ + f (U e))
    (hp₂_par : ∀ e : E, ∀ f : W (g e).2.1 → ZMod 2,
      (∑ w : W (g e).2.1, (f (p₂ e w).1 + f (p₂ e w).2)) = f ⊥ + f (V e))
    (hp₁_conn : ∀ e : E, (g e).1.2 = true → ∀ f : W (g e).1.1 → Bool,
      (∀ w : W (g e).1.1, f (p₁ e w).1 = f (p₁ e w).2) →
        ∀ a b : W (g e).1.1, f a = f b)
    (hp₂_conn : ∀ e : E, (g e).2.2 = true → ∀ f : W (g e).2.1 → Bool,
      (∀ w : W (g e).2.1, f (p₂ e w).1 = f (p₂ e w).2) →
        ∀ a b : W (g e).2.1, f a = f b)
    (hfloor_conn : ∀ i : I, ∀ f : W i → Bool,
      (∀ w : W i, f (floor i w).1 = f (floor i w).2) → ∀ a b : W i, f a = f b) :
    ∃ l, IsTour r l ∧
      ∀ c : (Σ i, W i) → (Σ i, W i) → ℝ,
        (∀ u v, c u v = c v u) →
        (∀ u, c u u = 0) →
        (∀ u v w, c u w ≤ c u v + c v w) →
        pathCost c r l r ≤
          (∑ e : E,
            (c ⟨(g e).1.1, U e⟩ ⟨(g e).2.1, V e⟩ +
              (∑ w : W (g e).1.1, c ⟨(g e).1.1, (p₁ e w).1⟩ ⟨(g e).1.1, (p₁ e w).2⟩) +
              (∑ w : W (g e).2.1, c ⟨(g e).2.1, (p₂ e w).1⟩ ⟨(g e).2.1, (p₂ e w).2⟩))) +
          ∑ i : I,
            if ∀ e : E, (g e).1 ≠ (i, true) ∧ (g e).2 ≠ (i, true)
            then 2 * ∑ w : W i, c ⟨i, (floor i w).1⟩ ⟨i, (floor i w).2⟩
            else 0 := by
  classical
  let S : Finset I := Finset.univ.filter fun i =>
    ∀ e : E, (g e).1 ≠ (i, true) ∧ (g e).2 ≠ (i, true)
  let L := E ⊕ (Σ e : E, W (g e).1.1) ⊕ (Σ e : E, W (g e).2.1) ⊕ (Bool × Σ i : ↥S, W i.1)
  let ends : L → (Σ i, W i) × (Σ i, W i)
    | .inl e => (⟨(g e).1.1, U e⟩, ⟨(g e).2.1, V e⟩)
    | .inr (.inl ⟨e, w⟩) => (⟨(g e).1.1, (p₁ e w).1⟩, ⟨(g e).1.1, (p₁ e w).2⟩)
    | .inr (.inr (.inl ⟨e, w⟩)) => (⟨(g e).2.1, (p₂ e w).1⟩, ⟨(g e).2.1, (p₂ e w).2⟩)
    | .inr (.inr (.inr (_, ⟨i, w⟩))) => (⟨i.1, (floor i.1 w).1⟩, ⟨i.1, (floor i.1 w).2⟩)
  have hsum {M : Type} [AddCommMonoid M] (φ : (Σ i, W i) → (Σ i, W i) → M) :
      (∑ x : L, φ (ends x).1 (ends x).2) =
        (∑ e : E,
          (φ ⟨(g e).1.1, U e⟩ ⟨(g e).2.1, V e⟩ +
            (∑ w : W (g e).1.1, φ ⟨(g e).1.1, (p₁ e w).1⟩ ⟨(g e).1.1, (p₁ e w).2⟩) +
            (∑ w : W (g e).2.1, φ ⟨(g e).2.1, (p₂ e w).1⟩ ⟨(g e).2.1, (p₂ e w).2⟩))) +
        ((∑ i ∈ S, ∑ w : W i, φ ⟨i, (floor i w).1⟩ ⟨i, (floor i w).2⟩) +
          (∑ i ∈ S, ∑ w : W i, φ ⟨i, (floor i w).1⟩ ⟨i, (floor i w).2⟩)) := by
    simp only [L, ends, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type,
      Fintype.sum_bool, sum_add_distrib]
    rw [Finset.sum_coe_sort S (fun i => ∑ w : W i, φ ⟨i, (floor i w).1⟩ ⟨i, (floor i w).2⟩)]
    ac_rfl
  have heven (f : (Σ i, W i) → ZMod 2) :
      (∑ x : L, (f (ends x).1 + f (ends x).2)) = 0 := by
    have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [hsum (fun u v => f u + f v), htwo, add_zero]
    have hterm (e : E) :
        f ⟨(g e).1.1, U e⟩ + f ⟨(g e).2.1, V e⟩ +
          (∑ w : W (g e).1.1, (f ⟨(g e).1.1, (p₁ e w).1⟩ + f ⟨(g e).1.1, (p₁ e w).2⟩)) +
          (∑ w : W (g e).2.1, (f ⟨(g e).2.1, (p₂ e w).1⟩ + f ⟨(g e).2.1, (p₂ e w).2⟩)) =
        f ⟨(g e).1.1, ⊥⟩ + f ⟨(g e).2.1, ⊥⟩ := by
      rw [hp₁_par e (fun w => f ⟨(g e).1.1, w⟩), hp₂_par e (fun w => f ⟨(g e).2.1, w⟩)]
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc
        f ⟨(g e).1.1, U e⟩ + f ⟨(g e).2.1, V e⟩ +
            (f ⟨(g e).1.1, ⊥⟩ + f ⟨(g e).1.1, U e⟩) +
            (f ⟨(g e).2.1, ⊥⟩ + f ⟨(g e).2.1, V e⟩)
            = f ⟨(g e).1.1, ⊥⟩ + f ⟨(g e).2.1, ⊥⟩ +
              2 * (f ⟨(g e).1.1, U e⟩ + f ⟨(g e).2.1, V e⟩) := by ring
        _ = f ⟨(g e).1.1, ⊥⟩ + f ⟨(g e).2.1, ⊥⟩ := by rw [h2, zero_mul, add_zero]
    calc
      (∑ e : E,
        (f ⟨(g e).1.1, U e⟩ + f ⟨(g e).2.1, V e⟩ +
          (∑ w : W (g e).1.1, (f ⟨(g e).1.1, (p₁ e w).1⟩ + f ⟨(g e).1.1, (p₁ e w).2⟩)) +
          (∑ w : W (g e).2.1, (f ⟨(g e).2.1, (p₂ e w).1⟩ + f ⟨(g e).2.1, (p₂ e w).2⟩))))
          = ∑ e : E, (f ⟨(g e).1.1, ⊥⟩ + f ⟨(g e).2.1, ⊥⟩) :=
            sum_congr rfl fun e _ => hterm e
      _ = 0 := hEven (fun i => f ⟨i, ⊥⟩)
  have hconn (f : (Σ i, W i) → Bool) (hf : ∀ x : L, f (ends x).1 = f (ends x).2) :
      ∀ a b : Σ i, W i, f a = f b := by
    have hblock (i : I) : ∀ w : W i, f ⟨i, w⟩ = f ⟨i, ⊥⟩ := by
      by_cases hi : i ∈ S
      · intro w
        exact hfloor_conn i (fun x => f ⟨i, x⟩)
          (fun x => hf (.inr (.inr (.inr (false, ⟨⟨i, hi⟩, x⟩))))) w ⊥
      · have hex : ∃ e : E, (g e).1 = (i, true) ∨ (g e).2 = (i, true) := by
          by_contra hno
          apply hi
          refine mem_filter.mpr ⟨mem_univ i, fun e => ?_⟩
          exact ⟨fun h => hno ⟨e, Or.inl h⟩, fun h => hno ⟨e, Or.inr h⟩⟩
        rcases hex with ⟨e, h1 | h2⟩
        · have hleg : (g e).1.1 = i := congrArg Prod.fst h1
          have hport : (g e).1.2 = true := congrArg Prod.snd h1
          have hconst : ∀ a b : W (g e).1.1, f ⟨(g e).1.1, a⟩ = f ⟨(g e).1.1, b⟩ :=
            hp₁_conn e hport (fun x => f ⟨(g e).1.1, x⟩)
              fun x => hf (.inr (.inl ⟨e, x⟩))
          have htrans : ∀ j : I, (g e).1.1 = j → ∀ w : W j, f ⟨j, w⟩ = f ⟨j, ⊥⟩ := by
            rintro _ rfl w
            exact hconst w ⊥
          exact htrans i hleg
        · have hleg : (g e).2.1 = i := congrArg Prod.fst h2
          have hport : (g e).2.2 = true := congrArg Prod.snd h2
          have hconst : ∀ a b : W (g e).2.1, f ⟨(g e).2.1, a⟩ = f ⟨(g e).2.1, b⟩ :=
            hp₂_conn e hport (fun x => f ⟨(g e).2.1, x⟩)
              fun x => hf (.inr (.inr (.inl ⟨e, x⟩)))
          have htrans : ∀ j : I, (g e).2.1 = j → ∀ w : W j, f ⟨j, w⟩ = f ⟨j, ⊥⟩ := by
            rintro _ rfl w
            exact hconst w ⊥
          exact htrans i hleg
    have hbots : ∀ i j : I, f ⟨i, ⊥⟩ = f ⟨j, ⊥⟩ := by
      apply hConn (fun i => f ⟨i, ⊥⟩)
      intro e
      calc
        f ⟨(g e).1.1, ⊥⟩ = f ⟨(g e).1.1, U e⟩ := (hblock (g e).1.1 (U e)).symm
        _ = f ⟨(g e).2.1, V e⟩ := hf (.inl e)
        _ = f ⟨(g e).2.1, ⊥⟩ := hblock (g e).2.1 (V e)
    intro a b
    calc
      f a = f ⟨a.1, ⊥⟩ := hblock a.1 a.2
      _ = f ⟨b.1, ⊥⟩ := hbots a.1 b.1
      _ = f b := (hblock b.1 b.2).symm
  obtain ⟨l, hl, hcost⟩ := parity_tour r ends heven hconn
  refine ⟨l, hl, fun c hc h0 ht => (hcost c hc h0 ht).trans_eq ?_⟩
  rw [hsum c]
  congr 1
  rw [← two_mul, Finset.mul_sum, show S = Finset.univ.filter (fun i =>
    ∀ e : E, (g e).1 ≠ (i, true) ∧ (g e).2 ≠ (i, true)) from rfl, Finset.sum_filter]

/-- Give a metric tour on `Σ i, W i` from an even, connected table `g` of port edges on `I`.
The tour cost is not more than the sum of external costs, path costs `d`, and `2 * m i` on legs with no `true` incidence. -/
theorem port_lift {I E : Type} {W : I → Type}
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (W i)] [∀ i, Bot (W i)] [Nontrivial (Σ i, W i)]
    [Fintype E]
    (c : (Σ i, W i) → (Σ i, W i) → ℝ)
    (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0)
    (ht : ∀ u v w, c u w ≤ c u v + c v w)
    (d : ∀ i : I, W i → ℝ)
    (m : I → ℝ)
    (r : Σ i, W i)
    (g : E → (I × Bool) × (I × Bool))
    (U : ∀ e : E, W (g e).1.1)
    (V : ∀ e : E, W (g e).2.1)
    (p₁ : ∀ e : E, W (g e).1.1 → W (g e).1.1 × W (g e).1.1)
    (p₂ : ∀ e : E, W (g e).2.1 → W (g e).2.1 × W (g e).2.1)
    (floor : ∀ i : I, W i → W i × W i)
    (hEven : ∀ f : I → ZMod 2, (∑ e : E, (f (g e).1.1 + f (g e).2.1)) = 0)
    (hConn : ∀ f : I → Bool,
      (∀ e : E, f (g e).1.1 = f (g e).2.1) → ∀ i j : I, f i = f j)
    (hp₁_par : ∀ e : E, ∀ f : W (g e).1.1 → ZMod 2,
      (∑ w : W (g e).1.1, (f (p₁ e w).1 + f (p₁ e w).2)) = f ⊥ + f (U e))
    (hp₂_par : ∀ e : E, ∀ f : W (g e).2.1 → ZMod 2,
      (∑ w : W (g e).2.1, (f (p₂ e w).1 + f (p₂ e w).2)) = f ⊥ + f (V e))
    (hp₁_conn : ∀ e : E, (g e).1.2 = true → ∀ f : W (g e).1.1 → Bool,
      (∀ w : W (g e).1.1, f (p₁ e w).1 = f (p₁ e w).2) →
        ∀ a b : W (g e).1.1, f a = f b)
    (hp₂_conn : ∀ e : E, (g e).2.2 = true → ∀ f : W (g e).2.1 → Bool,
      (∀ w : W (g e).2.1, f (p₂ e w).1 = f (p₂ e w).2) →
        ∀ a b : W (g e).2.1, f a = f b)
    (hfloor_conn : ∀ i : I, ∀ f : W i → Bool,
      (∀ w : W i, f (floor i w).1 = f (floor i w).2) → ∀ a b : W i, f a = f b)
    (hp₁_cost : ∀ e : E,
      (∑ w : W (g e).1.1, c ⟨(g e).1.1, (p₁ e w).1⟩ ⟨(g e).1.1, (p₁ e w).2⟩) ≤
        d (g e).1.1 (U e))
    (hp₂_cost : ∀ e : E,
      (∑ w : W (g e).2.1, c ⟨(g e).2.1, (p₂ e w).1⟩ ⟨(g e).2.1, (p₂ e w).2⟩) ≤
        d (g e).2.1 (V e))
    (hfloor_cost : ∀ i : I,
      (∑ w : W i, c ⟨i, (floor i w).1⟩ ⟨i, (floor i w).2⟩) ≤ m i) :
    ∃ l, IsTour r l ∧
      pathCost c r l r ≤
        (∑ e : E,
          (c ⟨(g e).1.1, U e⟩ ⟨(g e).2.1, V e⟩ +
            d (g e).1.1 (U e) + d (g e).2.1 (V e))) +
        ∑ i : I,
          if ∀ e : E, (g e).1 ≠ (i, true) ∧ (g e).2 ≠ (i, true)
          then 2 * m i
          else 0 := by
  obtain ⟨l, hl, hcost⟩ :=
    port_lift_edges r g U V p₁ p₂ floor hEven hConn
      hp₁_par hp₂_par hp₁_conn hp₂_conn hfloor_conn
  refine ⟨l, hl, (hcost c hc h0 ht).trans ?_⟩
  refine add_le_add ?_ ?_
  · refine sum_le_sum fun e _ => ?_
    linarith [hp₁_cost e, hp₂_cost e]
  · refine sum_le_sum fun i _ => ?_
    split_ifs
    · linarith [hfloor_cost i]
    · exact le_rfl

#print axioms port_lift_edges
#print axioms port_lift

end
end RailBridge
