import SquareSwitch.Bias

/-!
# Two prescribed switches

At most two square choices can be fixed in advance. All other squares
have exact half frequencies in a single list of connected rows.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {A B : Finset I} {i : I} {e : E}

variable [Fintype V] [Nonempty V] [Fintype I]

theorem prescribe (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h₆ : SixCuts g) (D A : Finset I) (hd : D.card ≤ 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ B : Fin (2*q) → Finset I,
      (∀ j, Connected g (s.row (B j))) ∧
      (∀ i ∈ D, ∀ j, i ∈ B j ↔ i ∈ A) ∧
      ∀ i ∉ D, (univ.filter fun j => i ∈ B j).card = q := by
  let b (i) : ℕ := if i ∈ D then (if i ∈ A then 2 else 0) else 1
  let x (i) := (b i : ℝ) / (2:ℕ)
  have hx (i) : x i ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : i ∈ D <;> by_cases ha : i ∈ A <;> norm_num [x,b,h,ha]
  have hb : (∑ i, |x i - 1/2|) ≤ 1 := by
    have he (i) : |x i - 1/2| = if i ∈ D then (1:ℝ)/2 else 0 := by
      by_cases h : i ∈ D <;> by_cases ha : i ∈ A <;> norm_num [x,b,h,ha]
    simp_rw [he]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have : (D.card : ℝ) ≤ 2 := by exact_mod_cast hd
    linarith
  have hp := pay_bias hg hq (s.mixed_width hq hn hl hg h₆) hx hb
  obtain ⟨q,hq',B,hc,hB⟩ := counts hg hq 2 (by decide) b hx hp
  refine ⟨q,hq',B,hc,?_,fun i hi => by simpa [b,hi] using hB i⟩
  intro i hi j
  by_cases ha : i ∈ A
  · have h : (univ.filter fun j => i ∈ B j) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,Fintype.card_fin,hB]
      simp [b,hi,ha,mul_comm]
    exact iff_of_true (mem_filter.mp (show j ∈ univ.filter (fun j => i ∈ B j) by rw [h]; simp)).2 ha
  have h : (univ.filter fun j => i ∈ B j) = ∅ := by
    rw [← card_eq_zero,hB]
    simp [b,hi,ha]
  refine iff_of_false (fun he => ?_) ha
  have hm : j ∈ univ.filter (fun j => i ∈ B j) := mem_filter.mpr ⟨mem_univ _,he⟩
  simp [h] at hm

theorem half_edges (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2) (h₆ : SixCuts g) :
    ∃ q : ℕ, 0 < q ∧ ∃ B : Fin (2*q) → Finset I,
      (∀ j, Connected g (s.row (B j))) ∧
      ∀ e, (univ.filter fun j => e ∈ s.row (B j)).card = q := by
  obtain ⟨q,hq',B,hc,_,hb⟩ := prescribe hg hq hn hl h₆ ∅ ∅ (by simp)
  refine ⟨q,hq',B,hc,fun e => ?_⟩
  have h := hb (s.idx e) (by simp)
  cases he : s.bit e
  · have h' := filter_card_add_filter_neg_card_eq_card
      (s := univ) (fun j => s.idx e ∈ B j)
    rw [card_univ,Fintype.card_fin,h] at h'
    simp only [row,color,mem_filter,mem_univ,true_and,mixed,he]
    simpa using (show (univ.filter fun j => s.idx e ∉ B j).card = q from by omega)
  simpa [row,color,mixed,he] using h

#print axioms prescribe
#print axioms half_edges

end Switches

end
end RailBridge.SquareSwitch
