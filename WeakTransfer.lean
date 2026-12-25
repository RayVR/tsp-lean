import OrdinaryLaw
import WeakBalance
import TwoShoreRank

/-!
# What each affordable distribution loses on a comparison

The budget applies to each edge separately. The state and comparison
charges must account for the full gap for every such distribution.
At the exceptional vertex, the second positive term can use only
the probability of a monochrome star.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype J] {g : E → V × V} {u t : V} {f : E} {r q : Fin 4 → E}
    {s k : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ} {Z : Fin 4 → ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ l : ℝ}
    {a : J → ℝ} {y : J → E → Bool} {F : J → Finset E}

omit [Fintype V] in
/-- Each normalized state charge is a signed sum of three separation deficits. -/
theorem star_mean (hp : p ∈ stdSimplex ℝ I) (hx : ∀ i, Parity g (x i))
    (hq : Function.Injective q) (hi : univ.image q = star g t)
    (hz : Z 1 + Z 2 + Z 3 = 0) :
    let d (j) := 2/3 - sep p x (q 0) (q j)
    2 * (∑ i, p i * Z (cutState (x i ∘ q))) =
      (Z 0 + 2 * Z 1) * d 1 + (Z 0 + 2 * Z 2) * d 2 + (Z 0 + 2 * Z 3) * d 3 := by
  intro d
  let R (i) (j) := 2 - 3 * stateDiff (cutState (x i ∘ q)) j
  have he (j : Fin 4) (hj : j ≠ 0) : (∑ i, p i * R i j) = 3 * d j := by
    unfold R d
    rw [expected_pair hp hx hq hi j hj]
    ring
  have hs (b : Fin 4) : 6 * Z b =
      (Z 0 + 2 * Z 1) * (2 - 3 * stateDiff b 1) +
      (Z 0 + 2 * Z 2) * (2 - 3 * stateDiff b 2) +
      (Z 0 + 2 * Z 3) * (2 - 3 * stateDiff b 3) := by
    fin_cases b <;> simp +decide [stateDiff] <;> linarith only [hz]
  have h : 6 * (∑ i, p i * Z (cutState (x i ∘ q))) =
      (Z 0 + 2 * Z 1) * (∑ i, p i * R i 1) +
      (Z 0 + 2 * Z 2) * (∑ i, p i * R i 2) +
      (Z 0 + 2 * Z 3) * (∑ i, p i * R i 3) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold R
    linear_combination p i * hs (cutState (x i ∘ q))
  rw [he 1 (by decide),he 2 (by decide),he 3 (by decide)] at h
  linarith only [h]

omit [Fintype V] in
/-- The sum of the three deficits is twice the monochrome probability. -/
theorem monoMass.star_eq (hp : p ∈ stdSimplex ℝ I) (hx : ∀ i, Parity g (x i))
    (hq : Function.Injective q) (hi : univ.image q = star g t) :
    let d (j) := 2/3 - sep p x (q 0) (q j)
    2 * monoMass p x (star g t) = d 1 + d 2 + d 3 := by
  intro d
  let A (j : Fin 4) := if j = 0 then (1:ℝ) else 0
  have he : monoMass p x (star g t) = ∑ i, p i * A (cutState (x i ∘ q)) := by
    refine sum_congr rfl fun i _ => ?_
    have he := hx i t
    rw [← hi,sum_image hq.injOn] at he
    have hiff : (∃ b, ∀ e ∈ star g t, x i e = b) ↔ cutState (x i ∘ q) = 0 := by
      rw [← hi]
      constructor
      · rintro ⟨b,hb⟩
        have hall j := hb _ (mem_image_of_mem q (mem_univ j))
        simp [cutState,hall]
      intro h
      refine ⟨x i (q 0),fun e hm => ?_⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hm
      refine Fin.cases rfl (fun j => ?_) j
      exact ((state_same _ he j).mpr (.inl h)).symm
    simp [hiff,A]
  rw [he]
  simpa +decide [A,d] using star_mean hp hx hq hi (Z := A) (by simp +decide [A])

variable (h : BalancedTest g u r s w
    (fun z => (∑ v, C v z) + l * (2 - 3 * diff (z (r k)) (z f))) ρ p x H)
    (b : AffordableTest g u r s a y F)
include h b

/-- Every affordable law that pays all ordinary charges loses on the comparison. -/
theorem BalancedTest.comparison_loss (hc : ∀ v, (∑ i, a i * C v (y i)) ≤ 0) :
    6 * ρ - 1 ≤ l * (2 - 3 * sep a y (r k) f) := by
  have hh := h.floor.charge_gap b
  simp only [mul_add,sum_add_distrib,mul_left_comm (a _) l,← mul_sum,
    comparison_mean b.mass] at hh
  have hcost : (∑ i, a i * ∑ v, C v (y i)) ≤ 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_nonpos fun v _ => hc v
  linarith only [hh,hcost]

/-- At a weak star, keep both signed deficits and the full comparison term. -/
theorem BalancedTest.weak_loss
    (hc : ∀ v, v ≠ t → (∑ i, a i * C v (y i)) ≤ 0)
    (hq : Function.Injective q) (hi : univ.image q = star g t)
    (hz : Z 1 + Z 2 + Z 3 = 0) (hread : ∀ z, C t z = Z (cutState (z ∘ q))) :
    let d (j) := 2/3 - sep a y (q 0) (q j)
    2 * (6 * ρ - 1 - l * (2 - 3 * sep a y (r k) f)) ≤
      (Z 0 + 2 * Z 1) * d 1 + (Z 0 + 2 * Z 2) * d 2 + (Z 0 + 2 * Z 3) * d 3 := by
  intro d
  have hh := h.floor.charge_gap b
  simp only [mul_add,sum_add_distrib,mul_left_comm (a _) l,← mul_sum,
    comparison_mean b.mass] at hh
  have hcost : (∑ i, a i * ∑ v, C v (y i)) ≤ ∑ i, a i * Z (cutState (y i ∘ q)) := by
    simp only [mul_sum,← hread]
    rw [sum_comm,← add_sum_erase univ (fun v => ∑ i, a i * C v (y i)) (mem_univ t)]
    exact add_le_of_nonpos_right (sum_nonpos fun v hv => hc v (mem_erase.mp hv).1)
  have he := star_mean b.mass b.even hq hi hz
  unfold d
  linarith only [hh,hcost,he]

/-- Mark either exceptional pair. The other pair can use only the
monochrome mass, after payment of the actual comparison charge. -/
theorem BalancedTest.mark_loss
    (hc : ∀ v, v ≠ t → (∑ i, a i * C v (y i)) ≤ 0)
    (hq : Function.Injective q) (hi : univ.image q = star g t)
    (hz : Z 1 + Z 2 + Z 3 = 0) (hz3 : Z 0 + 2 * Z 3 ≤ 0)
    (hread : ∀ z, C t z = Z (cutState (z ∘ q)))
    {m j : Fin 4} (hj : m = 1 ∧ j = 2 ∨ m = 2 ∧ j = 1)
    (hm : sep a y (q 0) (q m) = 2/3) (ha : ∀ i, i ≠ 0 → sep a y (q 0) (q i) ≤ 2/3) :
    6 * ρ - 1 ≤ l * (2 - 3 * sep a y (r k) f) +
      max 0 (Z 0 + 2 * Z j) * monoMass a y (star g t) ∧ monoMass a y (star g t) ≤ 1/3 := by
  have he := h.weak_loss b hc hq hi hz hread
  have hs := monoMass.star_eq b.mass b.even hq hi
  have h₃ := sub_nonneg.mpr (ha 3 (by decide))
  have h₂ := mul_nonpos_of_nonpos_of_nonneg hz3 h₃
  have hm' := sub_eq_zero.mpr hm.symm
  have hx := mul_le_mul_of_nonneg_right (le_max_right 0 (Z 0 + 2 * Z j))
    (sub_nonneg.mpr (ha j (by rcases hj with h|h <;> omega)))
  have hd := mul_nonneg (le_max_left 0 (Z 0 + 2 * Z j)) h₃
  have hy := congrArg (fun a => max 0 (Z 0 + 2 * Z j) * a) hs
  constructor
  · rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [hm',mul_zero] at he hy <;> linarith only [hx,hd,hy,he,h₂]
  have hv (i) : q i ∈ star g t := hi ▸ mem_image_of_mem q (mem_univ i)
  have hh := monoMass.sep_le (x := y) (Q := star g t) b.mass.1 b.mass.2
    (fun i _ h => (h _ (hv 0)).trans (h _ (hv m)).symm)
  linarith only [hh,hm]

#print axioms monoMass.star_eq
#print axioms BalancedTest.comparison_loss
#print axioms BalancedTest.mark_loss

end
end RailBridge.Paired
