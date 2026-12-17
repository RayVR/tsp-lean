import CyclicPositions
import OrderedTour
import RepresentativeSlack

/-!
# Twin vertices in an ordered tour

Each base vertex has two ordered copies. The lifted cost adds one to each
nonloop edge.
-/

namespace TwinOrder

open Finset TSPRealTours

noncomputable section

variable {V K : Type} [Fintype V] [LinearOrder V] [Fintype K]

/-- The numeric key of a labelled twin vertex. -/
def key (z : K → ℕ) (σ : V × Bool ≃ K × Bool) (u : V × Bool) : ℕ :=
  2 * z (σ u).1 + (σ u).2.toNat

/-- The base cost plus one on each nonloop edge. -/
def lift (c : V → V → ℝ) (u v : V × Bool) : ℝ :=
  if u = v then 0 else c u.1 v.1 + 1

omit [Fintype V] [LinearOrder V] [Fintype K] in
/-- An injective block index gives an injective twin key. -/
theorem key_injective (z : K → ℕ) (hz : Function.Injective z)
    (σ : V × Bool ≃ K × Bool) : Function.Injective (key z σ) := by
  intro u v huv
  apply σ.injective
  rcases hu : σ u with ⟨i, s⟩
  rcases hv : σ v with ⟨j, t⟩
  simp only [key, hu, hv, Prod.fst, Prod.snd] at huv
  have hij : i = j := by
    apply hz
    fin_cases s <;> fin_cases t <;> norm_num [Bool.toNat] at huv ⊢ <;> omega
  subst j
  have hst : s = t := by
    fin_cases s <;> fin_cases t <;> norm_num [Bool.toNat] at huv ⊢
  subst t
  rfl

omit [Fintype V] [Fintype K] in
/-- The lifted cost is zero on the diagonal. -/
theorem lift_diag (c : V → V → ℝ) (u : V × Bool) : lift c u u = 0 := by
  simp [lift]

omit [Fintype V] [Fintype K] in
/-- Each lifted nonloop edge has positive cost. -/
theorem lift_pos (c : V → V → ℝ) (hc : ∀ u v, 0 ≤ c u v)
    {u v : V × Bool} (huv : u ≠ v) : 0 < lift c u v := by
  simp only [lift, if_neg huv]
  linarith [hc u.1 v.1]

omit [Fintype V] [Fintype K] in
/-- A symmetric base cost gives a symmetric lifted cost. -/
theorem lift_symm (c : V → V → ℝ) (hc : ∀ u v, c u v = c v u)
    (u v : V × Bool) : lift c u v = lift c v u := by
  by_cases huv : u = v
  · subst v
    rfl
  · simp [lift, huv, Ne.symm huv, hc]

omit [Fintype V] [Fintype K] in
/-- The lifted cost satisfies the triangle inequality. -/
theorem lift_triangle (c : V → V → ℝ) (hn : ∀ u v, 0 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) (u v w : V × Bool) :
    lift c u w ≤ lift c u v + lift c v w := by
  by_cases huv : u = v
  · subst v
    simp [lift]
  · by_cases hvw : v = w
    · subst w
      simp [lift]
    · by_cases huw : u = w
      · subst w
        rw [lift_diag]
        exact add_nonneg (le_of_lt (lift_pos c hn huv))
          (le_of_lt (lift_pos c hn hvw))
      · simp only [lift, if_neg huv, if_neg hvw, if_neg huw]
        linarith [htri u.1 v.1 w.1]

omit [Fintype V] [Fintype K] in
/-- The lifted construction is a positive symmetric metric. -/
theorem lift_metric (c : V → V → ℝ) (hn : ∀ u v, 0 ≤ c u v)
    (hs : ∀ u v, c u v = c v u)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    (∀ u, lift c u u = 0) ∧
      (∀ u v, u ≠ v → 0 < lift c u v) ∧
      (∀ u v, lift c u v = lift c v u) ∧
      ∀ u v w, lift c u w ≤ lift c u v + lift c v w :=
  ⟨lift_diag c, fun _ _ ↦ lift_pos c hn, lift_symm c hs, lift_triangle c hn htri⟩

omit [Fintype K] in
/-- The lower bound adds one unit for each twin to the base bound. -/
theorem price_lower (hcard : 2 ≤ Fintype.card V)
    (z : K → ℕ) (hz : Function.Injective z) (σ : V × Bool ≃ K × Bool)
    (c : V → V → ℝ) (hc : ∀ u, c u u = 0)
    (_hn : ∀ u v, 0 ≤ c u v) (_hs : ∀ u v, c u v = c v u)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) (C : ℝ)
    (hC : ∀ r l, IsTour r l → C ≤ pathCost c r l r) :
    C + 2 * Fintype.card V ≤
      ∑ u, ∑ v, lift c u v *
        OrderedCycle.x (fun _ : Unit ↦ key z σ) u v () := by
  let f : Unit → V × Bool → ℕ := fun _ ↦ key z σ
  have hf : ∀ ω, Function.Injective (f ω) := fun _ ↦ key_injective z hz σ
  letI : LinearOrder (V × Bool) := LinearOrder.lift' (f ()) (hf ())
  have htwins : 2 ≤ Fintype.card (V × Bool) := by
    simp only [Fintype.card_prod, Fintype.card_bool]
    omega
  let e : V ↪ V × Bool :=
    ⟨fun u ↦ (u, false), fun _ _ h ↦ congrArg Prod.fst h⟩
  let c₀ : V × Bool → V × Bool → ℝ := fun u v ↦ c u.1 v.1
  have hc₀ : ∀ u, c₀ u u = 0 := fun u ↦ hc u.1
  have hrep : C ≤
      ∑ i : V, ∑ j : V, c₀ (e i) (e j) *
        OrderedCycle.x (fun ω i ↦ f ω (e i)) i j () := by
    have hf' : Function.Injective (fun i ↦ f () (e i)) :=
      (hf ()).comp e.injective
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨r⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨l, htour, hcost⟩ := OrderedCycle.exists_tour_cost hcard
      (fun _ : Unit ↦ fun i ↦ f () (e i)) hf' r
    calc
      C ≤ pathCost c r l r := hC r l htour
      _ = ∑ i : V, ∑ j : V, c₀ (e i) (e j) *
          OrderedCycle.x (fun ω i ↦ f ω (e i)) i j () := by
        simpa [c₀, e, f] using hcost c
  have hslack : 0 ≤
      ∑ q : V × V, ∑ u : V × Bool, ∑ v : V × Bool,
        (c₀ u v + c₀ (e q.1) u - c₀ (e q.1) v) *
          (OrderedCycle.x (fun ω i ↦ f ω (e i)) q.1 q.2 () *
            OrderedCycle.p f (e q.1) (e q.2) u v ()) := by
    apply sum_nonneg
    intro q _
    apply sum_nonneg
    intro u _
    apply sum_nonneg
    intro v _
    have hcoef : 0 ≤ c₀ u v + c₀ (e q.1) u - c₀ (e q.1) v := by
      dsimp [c₀, e]
      linarith [htri q.1 u.1 v.1]
    have hx : 0 ≤ OrderedCycle.x
        (fun ω i ↦ f ω (e i)) q.1 q.2 () := by
      simp only [OrderedCycle.x]
      split <;> norm_num
    have hp : 0 ≤ OrderedCycle.p f (e q.1) (e q.2) u v () := by
      simp only [OrderedCycle.p]
      split
      · simp only [OrderedCycle.x]
        split <;> norm_num
      · norm_num
    exact mul_nonneg hcoef (mul_nonneg hx hp)
  have hid := OrderedCycle.slack_identity f hf e hcard c₀ hc₀ C ()
  have hbase : C ≤
      ∑ u : V × Bool, ∑ v : V × Bool,
        c₀ u v * OrderedCycle.x f u v () := by
    linarith
  have hsplit :
      (∑ u : V × Bool, ∑ v : V × Bool,
        lift c u v * OrderedCycle.x f u v ()) =
      (∑ u : V × Bool, ∑ v : V × Bool,
        c₀ u v * OrderedCycle.x f u v ()) + 2 * Fintype.card V := by
    calc
      _ = ∑ u : V × Bool, ∑ v : V × Bool,
          (c₀ u v * OrderedCycle.x f u v () + OrderedCycle.x f u v ()) := by
        apply sum_congr rfl
        intro u _
        apply sum_congr rfl
        intro v _
        by_cases hnext : OrderedCycle.next (f ()) u v
        · simp [lift, c₀, OrderedCycle.x, hnext, hnext.1]
        · simp [OrderedCycle.x, hnext]
      _ = (∑ u : V × Bool, ∑ v : V × Bool,
          c₀ u v * OrderedCycle.x f u v ()) +
          ∑ u : V × Bool, ∑ v : V × Bool, OrderedCycle.x f u v () := by
        simp_rw [sum_add_distrib]
      _ = (∑ u : V × Bool, ∑ v : V × Bool,
          c₀ u v * OrderedCycle.x f u v ()) + 2 * Fintype.card V := by
        have hrow (u : V × Bool) : ∑ v, OrderedCycle.x f u v () = 1 :=
          OrderedCycle.x_row_sum htwins f hf u ()
        simp_rw [hrow]
        simp [Fintype.card_prod, mul_comm]
  change C + 2 * Fintype.card V ≤
    ∑ u, ∑ v, lift c u v * OrderedCycle.x f u v ()
  rw [hsplit]
  linarith

#print axioms key_injective
#print axioms lift_metric
#print axioms price_lower

end

end TwinOrder
