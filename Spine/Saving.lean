import MetricWalkBudget
import RailFold.Prices

/-!
# The common saving on the edges of a real point

Each member reserves two thirds of an extra edge. Test the enlarged load against every price.
Use a cheapest edge between distinct cities to pay for the reserve.
-/

namespace Spine

open Finset FractionalCuts TSPRealTours RailBridge RailBridge.Subdivision

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- A metric saving gives a common law of connected even walk tables. -/
theorem walk_law_of_metric_saving {x : V → V → ℝ} (hx : SubtourFeasible x) (r : V)
    (ht : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
      ∀ δ : ℝ, (∀ u v, u ≠ v → δ ≤ c u v) →
      ∃ l, IsTour r l ∧
        pathCost c r l r ≤ 4 / 3 * objective c x - 2 / 3 * δ) :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (f : A → V → V → ℕ),
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      (∀ a u v, f a u v = f a v u) ∧
      (∀ a u, f a u u = 0) ∧
      (∀ a g, PathSubtour.Nonconstant g →
        2 ≤ railCut (f a) g ∧ Even (railCut (f a) g)) ∧
      (∀ u v, (∑ a, p a * f a u v) ≤ 4 / 3 * x u v) ∧
      2 / 3 ≤ 1 / 2 * ∑ u, ∑ v,
        (4 / 3 * x u v - ∑ a, p a * f a u v) := by
  classical
  let E := V × V
  let O := {e : E // e.1 ≠ e.2}
  have hOne : Nonempty O := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    exact ⟨⟨(u, v), huv⟩⟩
  let A := {a : Finset E × Finset E //
    EvenState id a.1 ∧ Connected id (a.1 ∪ a.2)}
  let M := fun (a : A) (e : E) ↦
    if e.1 = e.2 then 0 else
      (if e ∈ a.val.1 then 1 else 0) + 2 * (if e ∈ a.val.2 then 1 else 0 : ℕ)
  let L := fun (j : A × O) (e : E) ↦
    (M j.1 e : ℝ) + 2 / 3 * if e = j.2.val then 1 else 0
  let b := fun e : E ↦ 2 / 3 * x e.1 e.2
  have hall : Connected (id : E → V × V) univ :=
    fun g hg u v ↦ hg (u, v) (mem_univ _)
  have hload (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
      ∃ j : A × O, ∑ e, L j e * w e ≤ ∑ e, b e * w e := by
    let ow : O → ℝ := fun e ↦ w e.val
    obtain ⟨e₀, _, he₀⟩ := exists_min_image (univ : Finset O) ow univ_nonempty
    obtain ⟨c, hs, hd, hn, htri, hedge, hroute⟩ := parity_metric id hall w hw
    have hδ : ∀ u v, u ≠ v → w e₀.val ≤ c u v := by
      intro u v huv
      obtain ⟨P, hP, hcost⟩ := hroute u v
      rw [← hcost]
      exact RailFold.route_lower id hw (w e₀.val)
        (fun e he ↦ he₀ ⟨e, he⟩ (mem_univ _)) huv hP
    obtain ⟨l, hl, hsave⟩ := ht c hs hd hn htri (w e₀.val) hδ
    obtain ⟨s, F, he, hc, hcost⟩ := compress_routes id r w hw hroute l hl
    let a : A := ⟨(s, F), he, hc⟩
    refine ⟨(a, e₀), ?_⟩
    have hM : (∑ e, (M a e : ℝ) * w e) ≤
        (∑ e ∈ s, w e) + 2 * ∑ e ∈ F, w e := by
      calc
        _ ≤ ∑ e, (((if e ∈ s then 1 else 0) +
            2 * (if e ∈ F then 1 else 0 : ℕ) : ℕ) : ℝ) * w e := by
          apply sum_le_sum
          intro e _
          by_cases hloop : e.1 = e.2
          · simp only [M, hloop, if_pos, Nat.cast_zero, zero_mul]
            exact mul_nonneg (by positivity) (hw e)
          · simp [M, a, hloop]
        _ = _ := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ite,
            Nat.cast_one, Nat.cast_zero, add_mul, mul_assoc, ite_mul, one_mul, zero_mul,
            sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
    have hobj : 4 / 3 * objective c x ≤ ∑ e, b e * w e := by
      unfold objective
      rw [Fintype.sum_prod_type]
      calc
        4 / 3 * (1 / 2 * ∑ u, ∑ v, c u v * x u v) =
            2 / 3 * ∑ u, ∑ v, c u v * x u v := by ring
        _ = ∑ u, 2 / 3 * ∑ v, c u v * x u v := by rw [mul_sum]
        _ = ∑ u, ∑ v, 2 / 3 * (c u v * x u v) := by
              apply sum_congr rfl
              intro u _
              rw [mul_sum]
        _ = ∑ u, ∑ v, (2 / 3 * x u v) * c u v := by
              apply sum_congr rfl
              intro u _
              apply sum_congr rfl
              intro v _
              ring
        _ ≤ ∑ u, ∑ v, (2 / 3 * x u v) * w (u, v) := by
          apply sum_le_sum
          intro u _
          apply sum_le_sum
          intro v _
          exact mul_le_mul_of_nonneg_left (hedge (u, v))
            (mul_nonneg (by norm_num) (hx.nonneg u v))
        _ = _ := by rfl
    have hextra : (∑ e : E, (2 / 3 * if e = e₀.val then 1 else 0) * w e) =
        2 / 3 * w e₀.val := by
      rw [Fintype.sum_eq_single e₀.val]
      · simp
      · intro e he
        simp [he]
    calc
      ∑ e, L (a, e₀) e * w e =
          (∑ e, (M a e : ℝ) * w e) + 2 / 3 * w e₀.val := by
            simp only [L, add_mul, sum_add_distrib]
            rw [hextra]
      _ ≤ ((∑ e ∈ s, w e) + 2 * ∑ e ∈ F, w e) + 2 / 3 * w e₀.val :=
        add_le_add_right hM _
      _ ≤ pathCost c r l r + 2 / 3 * w e₀.val := add_le_add_right hcost _
      _ ≤ 4 / 3 * objective c x := by linarith
      _ ≤ _ := hobj
  obtain ⟨p, hp, hp1, hpL⟩ := load_distribution L hload
  let f := fun (j : A × O) (u v : V) ↦ M j.1 (u, v) + M j.1 (v, u)
  have hML (e : E) : (∑ j, p j * (M j.1 e : ℝ)) ≤ b e := by
    calc
      _ ≤ ∑ j, p j * L j e := by
        apply sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hp j)
        simp only [L]
        apply le_add_of_nonneg_right
        apply mul_nonneg (by norm_num)
        split <;> norm_num
      _ ≤ _ := hpL e
  refine ⟨A × O, inferInstance, p, f, hp, hp1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j u v
    simp only [f]
    omega
  · intro j u
    simp [f, M]
  · intro j g hg
    let m := fun e : E ↦
      (if e ∈ j.1.val.1 then 1 else 0) +
        2 * (if e ∈ j.1.val.2 then 1 else 0 : ℕ)
    have hs := state_cut j.1.val.1 j.1.val.2 j.1.property.1 j.1.property.2 g hg
    have heq : railCut (f j) g =
        railCut (fun u v ↦ m (u, v) + m (v, u)) g := by
      unfold railCut
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro v hv
      have hgu : g u = true := (mem_filter.mp hu).2
      have hgv : g v = false := (mem_filter.mp hv).2
      have huv : u ≠ v := by
        intro h
        subst v
        simp [hgu] at hgv
      simp [f, M, m, huv, huv.symm]
    rw [heq]
    simpa only [m] using hs
  · intro u v
    calc
      (∑ j, p j * f j u v) =
          (∑ j, p j * (M j.1 (u, v) : ℝ)) +
            ∑ j, p j * (M j.1 (v, u) : ℝ) := by
        simp only [f, Nat.cast_add, mul_add, sum_add_distrib]
      _ ≤ b (u, v) + b (v, u) := add_le_add (hML (u, v)) (hML (v, u))
      _ = 4 / 3 * x u v := by
        simp only [b, hx.symm v u]
        ring
  · have hcoord (e : E) :
        (∑ j, p j * (2 / 3 * if e = j.2.val then 1 else 0)) ≤
          b e - ∑ j, p j * (M j.1 e : ℝ) := by
      have h := hpL e
      simp only [L, mul_add, sum_add_distrib] at h
      linarith
    have hspare_sum (j : A × O) :
        (∑ e : E, p j * (2 / 3 * if e = j.2.val then 1 else 0)) = p j * (2 / 3) := by
      rw [Fintype.sum_eq_single j.2.val]
      · simp
      · intro e he
        simp [he]
    have hspare : 2 / 3 ≤
        ∑ e : E, (b e - ∑ j, p j * (M j.1 e : ℝ)) := by
      calc
        2 / 3 = ∑ j, p j * (2 / 3) := by rw [← sum_mul, hp1, one_mul]
        _ = ∑ j, ∑ e : E,
            p j * (2 / 3 * if e = j.2.val then 1 else 0) := by
              apply sum_congr rfl
              intro j _
              exact (hspare_sum j).symm
        _ = ∑ e : E, ∑ j,
            p j * (2 / 3 * if e = j.2.val then 1 else 0) := sum_comm
        _ ≤ _ := sum_le_sum fun e _ ↦ hcoord e
    let d := fun u v ↦ b (u, v) - ∑ j, p j * (M j.1 (u, v) : ℝ)
    have hpoint (u v : V) :
        4 / 3 * x u v - ∑ j, p j * f j u v = d u v + d v u := by
      simp only [f, Nat.cast_add, mul_add, sum_add_distrib, d, b, hx.symm v u]
      ring
    have hswap : (∑ u, ∑ v, d v u) = ∑ u, ∑ v, d u v := by
      rw [sum_comm]
    rw [show (∑ e : E, (b e - ∑ j, p j * (M j.1 e : ℝ))) =
        ∑ u, ∑ v, d u v by rw [Fintype.sum_prod_type]] at hspare
    apply hspare.trans_eq
    calc
      (∑ u, ∑ v, d u v) = 1 / 2 * ∑ u, ∑ v, (d u v + d v u) := by
        simp_rw [sum_add_distrib]
        rw [hswap]
        ring
      _ = _ := by
        congr 1
        apply sum_congr rfl
        intro u _
        apply sum_congr rfl
        intro v _
        exact (hpoint u v).symm

#print axioms walk_law_of_metric_saving

end

end Spine
