import SquareWeights

/-!
# Weight on two sets in small cuts

Each cut below five quarters contains all edges of `J` or all edges of `K`.
Give each set one unit of weight. Use the maximum of the two weights on each edge.
-/

namespace RailBridge

open Finset

/-- A weight on `S` in proportion to `a` has sum `1` when the sum on `S` is `1/16` or more. -/
private lemma unit_on_set {I : Type} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (S : Finset I) (hS : (1 : ℝ) / 16 ≤ ∑ i ∈ S, a i) :
    ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = 1 ∧ (∀ i, c i ≤ 16 * a i) ∧
      (∀ i, c i ≤ 1) ∧ ∀ i, i ∉ S → c i = 0 := by
  let s : ℝ := ∑ i ∈ S, a i
  have hs : 0 < s := by linarith
  let c : I → ℝ := fun i => if i ∈ S then a i / s else 0
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    dsimp only [c]
    split_ifs
    · exact div_nonneg (ha i) hs.le
    · exact le_rfl
  have hsum : ∑ i, c i = 1 := by
    simp only [c, sum_ite_mem, univ_inter, ← sum_div]
    exact div_self hs.ne'
  refine ⟨c, hc0, hsum, fun i => ?_, fun i => ?_, fun i hi => by simp [c, hi]⟩
  · dsimp only [c]
    split_ifs
    · rw [div_le_iff₀ hs]
      nlinarith [ha i]
    · linarith [ha i]
  · calc
      c i ≤ ∑ j, c j := single_le_sum (fun j _ => hc0 j) (mem_univ i)
      _ = 1 := hsum

/-- The maximum of unit weights on `J` and `K` gives each cut a total weight of `5` or more. -/
theorem two_light_cuts {I V : Type} [Fintype I] [DecidableEq I]
    (d : I → V × V) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (J K : Finset I) (hJ : (1:ℝ)/16 ≤ ∑ i ∈ J, a i) (hK : (1:ℝ)/16 ≤ ∑ i ∈ K, a i)
    (h1 : ∀ g : V → Bool, (∃ u v, g u ≠ g v) →
      1 ≤ ∑ i, if g (d i).1 ≠ g (d i).2 then a i else 0)
    (hweak : ∀ g : V → Bool, (∃ u v, g u ≠ g v) →
      (∑ i, if g (d i).1 ≠ g (d i).2 then a i else 0) < 5/4 →
      (∀ i ∈ J, g (d i).1 ≠ g (d i).2) ∨ (∀ i ∈ K, g (d i).1 ≠ g (d i).2)) :
    ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧ (∑ i, b i) ≤ 2 ∧ (∀ i, b i ≤ 16 * a i) ∧
      (∀ i, b i ≤ 1) ∧
      ∀ g : V → Bool, (∃ u v, g u ≠ g v) →
        5 ≤ ∑ i, if g (d i).1 ≠ g (d i).2 then 4 * a i + b i else 0 := by
  obtain ⟨cJ, hcJ0, hcJs, hcJa, hcJ1, hcJz⟩ := unit_on_set a ha J hJ
  obtain ⟨cK, hcK0, hcKs, hcKa, hcK1, hcKz⟩ := unit_on_set a ha K hK
  let b : I → ℝ := fun i => max (cJ i) (cK i)
  have hb0 : ∀ i, 0 ≤ b i := fun i => le_max_of_le_left (hcJ0 i)
  refine ⟨b, hb0, ?_, fun i => max_le (hcJa i) (hcKa i), fun i => max_le (hcJ1 i) (hcK1 i),
    fun g hg => ?_⟩
  · calc
      ∑ i, b i ≤ ∑ i, (cJ i + cK i) :=
        sum_le_sum fun i _ =>
          max_le (le_add_of_nonneg_right (hcK0 i)) (le_add_of_nonneg_left (hcJ0 i))
      _ = (∑ i, cJ i) + ∑ i, cK i := sum_add_distrib
      _ = 2 := by linarith
  · have hsplit :
        (∑ i, if g (d i).1 ≠ g (d i).2 then 4 * a i + b i else 0) =
          4 * (∑ i, if g (d i).1 ≠ g (d i).2 then a i else 0) +
            ∑ i, if g (d i).1 ≠ g (d i).2 then b i else 0 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    by_cases hlt : (∑ i, if g (d i).1 ≠ g (d i).2 then a i else 0) < 5/4
    · have hcut : ∀ (S : Finset I) (c : I → ℝ),
          (∑ i, c i = 1) → (∀ i, c i ≤ b i) → (∀ i, i ∉ S → c i = 0) →
          (∀ i ∈ S, g (d i).1 ≠ g (d i).2) →
          1 ≤ ∑ i, if g (d i).1 ≠ g (d i).2 then b i else 0 := by
        intro S c hcs hcb hcz hcross
        rw [← hcs]
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ S
        · simp [hcross i hi, hcb i]
        · rw [hcz i hi]
          split_ifs <;> [exact hb0 i; exact le_rfl]
      have hbcut : 1 ≤ ∑ i, if g (d i).1 ≠ g (d i).2 then b i else 0 := by
        rcases hweak g hg hlt with hcross | hcross
        · exact hcut J cJ hcJs (fun i => le_max_left _ _) hcJz hcross
        · exact hcut K cK hcKs (fun i => le_max_right _ _) hcKz hcross
      linarith [h1 g hg]
    · have hbnonneg : 0 ≤ ∑ i, if g (d i).1 ≠ g (d i).2 then b i else 0 :=
        sum_nonneg fun i _ => by split_ifs <;> [exact hb0 i; exact le_rfl]
      linarith

#print axioms two_light_cuts

end RailBridge
