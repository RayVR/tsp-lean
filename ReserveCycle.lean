import ThirdConnection
import MixedFarkas
import BridgeExchange

/-!
# Connection bound with a reserve set

Each edge in `S` has a discount of `t`.
The edges in `X` supply more capacity.
After normalization, each cut has capacity two or more.
-/

namespace RailBridge

open Finset

open scoped Matrix

/-- Each nonnegative cost has a connected set with cost less than or equal to the capacity sum.
The theorem gives a convex combination of connected sets with edge sums less than or equal to the capacity. -/
theorem connection_distribution {V E : Type} [Fintype E] [DecidableEq E]
    (d : E → V × V) (b : E → ℝ)
    (h : ∀ c : E → ℝ, (∀ i, 0 ≤ c i) →
      ∃ T : Finset E, Connected d T ∧ (∑ i ∈ T, c i) ≤ ∑ i, b i * c i) :
    ∃ (R : Type) (_ : Fintype R) (w : R → ℝ) (T : R → Finset E),
      (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧ (∀ s, Connected d (T s)) ∧
      ∀ i, (∑ s, w s * if i ∈ T s then (1:ℝ) else 0) ≤ b i := by
  classical
  let R := { T : Finset E // Connected d T }
  let g : E → E → ℝ := fun i e => if e = i then 1 else 0
  let f : R → E → ℝ := fun s e => (if e ∈ s.1 then (1 : ℝ) else 0) - b e
  have halt : ∀ c : E → ℝ, (∀ i, 0 ≤ g i ⬝ᵥ c) → ∃ s : R, f s ⬝ᵥ c ≤ 0 := by
    intro c hc
    have hc' : ∀ i, 0 ≤ c i := by
      intro i
      simpa [g, dotProduct] using hc i
    obtain ⟨T, hT, hle⟩ := h c hc'
    refine ⟨⟨T, hT⟩, ?_⟩
    have hdot : f ⟨T, hT⟩ ⬝ᵥ c = (∑ i ∈ T, c i) - ∑ i, b i * c i := by
      simp [f, dotProduct, sub_mul, sum_sub_distrib, ite_mul]
    linarith
  obtain ⟨a, w, ha, hw, hw1, hsum⟩ := MixedFarkas.mixed_alternative g f halt
  refine ⟨R, inferInstance, w, Subtype.val, hw, hw1, fun s => s.2, ?_⟩
  intro i
  have hi := hsum i
  have hg : ∑ j : E, a j * g j i = a i := by
    simp [g]
  have hf : ∑ s : R, w s * f s i =
      (∑ s : R, w s * if i ∈ s.1 then (1 : ℝ) else 0) - b i := by
    simp [f, mul_sub, sum_sub_distrib, ← sum_mul, hw1]
  linarith [ha i]

#print axioms RailBridge.connection_distribution

lemma cycle_param_bounds (k : ℕ) (hk : 3 ≤ k) (t : ℝ) (ht' : t ≤ 4 / (k : ℝ) ^ 2) :
    0 < 1 - t ∧ t ≤ 2 / (k : ℝ) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have h4 : 4 / (k : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have h2 : 4 / (k : ℝ) ^ 2 ≤ 2 / (k : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hkpos]
    nlinarith
  exact ⟨by linarith, ht'.trans h2⟩

private lemma large_cut_bound (k m : ℕ) (hk : 3 ≤ k) (hm : k + 2 ≤ m)
    (t : ℝ) (ht' : t ≤ 4 / (k : ℝ) ^ 2) :
    2 * (1 - t) ≤ (m : ℝ) * (2 / (k : ℝ) - t) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : t ≤ 2 / (k : ℝ) := (cycle_param_bounds k hk t ht').2
  have hm' : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hkt : (k : ℝ) * t ≤ 4 / (k : ℝ) := by
    rw [le_div_iff₀ hkpos]
    have hmul : t * (k : ℝ) ^ 2 ≤ 4 := (le_div_iff₀ (by positivity)).mp ht'
    nlinarith
  have hstep : 2 * (1 - t) ≤ ((k : ℝ) + 2) * (2 / (k : ℝ) - t) := by
    have hmul : (k : ℝ) * (2 / (k : ℝ)) = 2 := mul_div_cancel₀ 2 hkpos.ne'
    have hexpand : ((k : ℝ) + 2) * (2 / (k : ℝ) - t) = 2 + 4 / (k : ℝ) - (k : ℝ) * t - 2 * t := by
      calc
        ((k : ℝ) + 2) * (2 / (k : ℝ) - t)
          = (k : ℝ) * (2 / (k : ℝ)) + 2 * (2 / (k : ℝ)) - (k : ℝ) * t - 2 * t := by ring
        _ = 2 + 4 / (k : ℝ) - (k : ℝ) * t - 2 * t := by rw [hmul]; ring
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_right hm' (sub_nonneg.mpr h2))

private lemma cut_lower_bound {E V : Type} [Fintype E] [DecidableEq E]
    (p : E → V × V) (k : ℕ) (hk : 3 ≤ k) (S X : Finset E)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 4 / (k : ℝ) ^ 2) (g : V → Bool)
    (hm : k ≤ (univ.filter fun i => g (p i).1 ≠ g (p i).2).card)
    (htwo : (univ.filter fun i => g (p i).1 ≠ g (p i).2).card < k + 2 →
      ((S \ X).filter fun i => g (p i).1 ≠ g (p i).2).card ≤ 2) :
    2 ≤ ∑ i, if g (p i).1 ≠ g (p i).2 then
      (2 / (k : ℝ) - (if i ∈ S then t else 0)) / (1 - t) +
        (if i ∈ X then t / (1 - t) else 0) else 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1t : 0 < 1 - t := (cycle_param_bounds k hk t ht').1
  let C : Finset E := univ.filter fun i => g (p i).1 ≠ g (p i).2
  have hsum :
      (∑ i, if g (p i).1 ≠ g (p i).2 then
          (2 / (k : ℝ) - (if i ∈ S then t else 0)) / (1 - t) +
            (if i ∈ X then t / (1 - t) else 0) else 0) =
        (∑ i ∈ C, (2 / (k : ℝ) - (if i ∈ S then t else 0) + (if i ∈ X then t else 0))) /
          (1 - t) := by
    rw [← sum_filter]
    simp_rw [div_eq_mul_inv]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hsum, le_div_iff₀ h1t]
  by_cases hlt : C.card < k + 2
  · have hpt : ∀ i ∈ C,
        2 / (k : ℝ) - (if i ∈ S \ X then t else 0) ≤
          2 / (k : ℝ) - (if i ∈ S then t else 0) + (if i ∈ X then t else 0) := by
      intro i _
      by_cases hS : i ∈ S <;> by_cases hX : i ∈ X <;> simp [hS, hX, ht]
    have hfilt : C.filter (· ∈ S \ X) = (S \ X).filter fun i => g (p i).1 ≠ g (p i).2 := by
      ext i
      simp [C, and_comm]
    have hloss : ((C.filter (· ∈ S \ X)).card : ℝ) ≤ 2 := by
      rw [hfilt]
      exact_mod_cast htwo hlt
    have hcard : (k : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hm
    have hbase : 2 ≤ (C.card : ℝ) * (2 / (k : ℝ)) := by
      have hmul : (k : ℝ) * (2 / (k : ℝ)) = 2 := mul_div_cancel₀ 2 hkpos.ne'
      have hpos : 0 ≤ 2 / (k : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_right hcard hpos]
    have hsub :
        (C.card : ℝ) * (2 / (k : ℝ)) - ((C.filter (· ∈ S \ X)).card : ℝ) * t ≤
          ∑ i ∈ C, (2 / (k : ℝ) - (if i ∈ S then t else 0) + (if i ∈ X then t else 0)) := by
      calc
        (C.card : ℝ) * (2 / (k : ℝ)) - ((C.filter (· ∈ S \ X)).card : ℝ) * t
          = (∑ _i ∈ C, (2 / (k : ℝ))) - ∑ i ∈ C, if i ∈ S \ X then t else 0 := by
              rw [sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ C, (2 / (k : ℝ) - (if i ∈ S \ X then t else 0)) := by
              rw [sum_sub_distrib]
        _ ≤ _ := sum_le_sum hpt
    have hloss_t : ((C.filter (· ∈ S \ X)).card : ℝ) * t ≤ 2 * t :=
      mul_le_mul_of_nonneg_right hloss ht
    linarith
  · have hpt : ∀ i ∈ C,
        2 / (k : ℝ) - t ≤
          2 / (k : ℝ) - (if i ∈ S then t else 0) + (if i ∈ X then t else 0) := by
      intro i _
      split_ifs <;> linarith
    have hlb : (C.card : ℝ) * (2 / (k : ℝ) - t) ≤
        ∑ i ∈ C, (2 / (k : ℝ) - (if i ∈ S then t else 0) + (if i ∈ X then t else 0)) := by
      calc
        (C.card : ℝ) * (2 / (k : ℝ) - t) = ∑ _i ∈ C, (2 / (k : ℝ) - t) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hpt
    exact (large_cut_bound k C.card hk (by omega) t ht').trans hlb

/-- A spanning connection has a total cost of the discounted bound or less. -/
theorem cycle_residual {E V : Type} [Fintype E] [DecidableEq E] [Fintype V]
    [DecidableEq V] [Nonempty V] (p : E → V × V) (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : V → Bool, (∃ u v, g u ≠ g v) →
      k ≤ (univ.filter fun i => g (p i).1 ≠ g (p i).2).card)
    (S X : Finset E)
    (htwo : ∀ g : V → Bool, (∃ u v, g u ≠ g v) →
      (univ.filter fun i => g (p i).1 ≠ g (p i).2).card < k+2 →
      ((S \ X).filter fun i => g (p i).1 ≠ g (p i).2).card ≤ 2)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 4 / (k:ℝ)^2) (hx : t * X.card ≤ 1 - t)
    (c : E → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ T : Finset E, Connected p T ∧ (∑ i ∈ T, c i) ≤
      ∑ i, ((2/(k : ℝ) - (if i ∈ S then t else 0)) / (1-t)) * c i := by
  have ⟨h1t, h2k⟩ := cycle_param_bounds k hk t ht'
  let b : E → ℝ := fun i => (2 / (k : ℝ) - (if i ∈ S then t else 0)) / (1 - t)
  let u : E → ℝ := fun i => if i ∈ X then t / (1 - t) else 0
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    dsimp [b]
    refine div_nonneg ?_ h1t.le
    split_ifs <;> linarith
  have hu : ∀ i, 0 ≤ u i := by
    intro i
    dsimp [u]
    split_ifs
    · exact div_nonneg ht h1t.le
    · exact le_rfl
  have hbudget : 0 * (Fintype.card V : ℝ) + 2 * ∑ i, u i ≤ 2 := by
    have hsumu : (∑ i, u i) = (X.card : ℝ) * (t / (1 - t)) := by
      dsimp [u]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    have hle1 : (X.card : ℝ) * (t / (1 - t)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one h1t]
      linarith
    linarith
  have hwcut : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ (∅ : Finset E), g (p e).1 = g (p e).2) →
      2 - 0 ≤ ∑ i, if g (p i).1 ≠ g (p i).2 then b i + u i else 0 := by
    intro g hg _
    simpa [b, u] using cut_lower_bound p k hk S X t ht ht' g (hcut g hg) (htwo g hg)
  obtain ⟨T, hconn, hcost⟩ :=
    discounted_connection p ∅ b hb u hu 0 le_rfl hbudget hwcut c hc
  exact ⟨T, by simpa using hconn, hcost⟩

#print axioms cycle_residual

end RailBridge
