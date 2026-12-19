import HexagonEdges
import CycleMatching
import HexagonReduction
import HexagonPattern

/-!
# Perfect matchings and the cost of repairs

If each edge occurs in one third of a list of matchings, some matching has one third of the cost or more.
Keep the complementary cycles. Add two copies of each edge of a repair set.
Removal of redundant pairs preserves the two single edges at each vertex.
-/

namespace Hexagon

open Finset

theorem expensive_matching {E J : Type} [Fintype E] [DecidableEq E] [Fintype J] [Nonempty J]
    (F : J → Finset E)
    (hf : ∀ e, 3 * (univ.filter fun j => e ∈ F j).card = Fintype.card J)
    (c : E → ℝ) : ∃ j, (∑ e, c e) ≤ 3 * ∑ e ∈ F j, c e := by
  obtain ⟨j,hj⟩ := CyclePorts.cheap_of_uniform F hf (fun e => - c e)
  refine ⟨j,?_⟩
  rw [sum_neg_distrib,sum_neg_distrib,mul_neg,neg_le_neg_iff] at hj
  exact_mod_cast hj

theorem repaired {V E : Type} [Fintype E] [DecidableEq E] (w : Wiring V E)
    (P T : Finset E) (hp : ∀ v, ∃! i, w.edge v i ∈ P)
    (ht : RailBridge.Connected w.ends (Pᶜ ∪ T))
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ m : E → ℕ, Walk w m ∧ (∀ e, m e = 1 ↔ e ∉ P) ∧
      (∑ e, (m e : ℝ) * c e) ≤ (∑ e, c e) - (∑ e ∈ P, c e) + 2 * ∑ e ∈ T, c e := by
  let n : E → ℕ := fun e => (if e ∈ P then 0 else 1) + (if e ∈ T then 2 else 0)
  have hconn : ∀ g : V → Bool, (∀ e, 0 < n e → g (w.ends e).1 = g (w.ends e).2) →
      ∀ v u, g v = g u := by
    intro g hg
    apply ht g
    intro e he
    apply hg e
    rcases mem_union.mp he with hP | hT
    · have hnotP : e ∉ P := mem_compl.mp hP
      simp [n, hnotP]
    · simp [n, hT]
  have heven : ∀ v, Even (∑ i, n (w.edge v i)) := by
    intro v
    obtain ⟨i₀, hi₀, huniq⟩ := hp v
    simp only [n]
    rw [sum_add_distrib]
    refine Even.add ?_ ?_
    · have htwo : (∑ i : Slot, if w.edge v i ∈ P then 0 else 1) = 2 := by
        have hcongr : (∑ i : Slot, if w.edge v i ∈ P then 0 else 1) =
            ∑ i : Slot, if i = i₀ then 0 else 1 := by
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : i = i₀
          · subst hi
            simp [hi₀]
          · have hnot : w.edge v i ∉ P := fun hmem => hi (huniq i hmem)
            simp [hi, hnot]
        rw [hcongr]
        fin_cases i₀ <;> decide
      rw [htwo]
      exact even_two
    · refine ⟨∑ i : Slot, if w.edge v i ∈ T then 1 else 0, ?_⟩
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
  have hcost : (∑ e : E, (n e : ℝ) * c e) =
      (∑ e : E, c e) - (∑ e ∈ P, c e) + 2 * (∑ e ∈ T, c e) := by
    have hsplit : (∑ e : E, (n e : ℝ) * c e) =
        (∑ e : E, if e ∈ P then (0 : ℝ) else c e) + (∑ e : E, if e ∈ T then 2 * c e else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      simp only [n]
      split_ifs <;> push_cast <;> ring
    have hPsum : (∑ e : E, if e ∈ P then (0 : ℝ) else c e) = (∑ e : E, c e) - ∑ e ∈ P, c e := by
      have htotal : (∑ e : E, c e) =
          (∑ e : E, if e ∈ P then c e else 0) + (∑ e : E, if e ∈ P then 0 else c e) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        by_cases hP : e ∈ P <;> simp [hP]
      have hmem : (∑ e : E, if e ∈ P then c e else 0) = ∑ e ∈ P, c e := by
        rw [sum_ite_mem, univ_inter]
      linarith
    have hTsum : (∑ e : E, if e ∈ T then 2 * c e else 0) = 2 * ∑ e ∈ T, c e := by
      rw [mul_sum, sum_ite_mem, univ_inter]
    linarith
  obtain ⟨m, hm, hle, hpar⟩ := reduce_walk w n hconn heven
  refine ⟨m, hm, ?_, ?_⟩
  · intro e
    have hmod : m e % 2 = n e % 2 := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val (hpar e)
    have hbound := hm.bound e
    by_cases he : e ∈ P <;> by_cases ht' : e ∈ T <;>
      simp [n, he, ht'] at hmod ⊢ <;> omega
  · calc
      (∑ e, (m e : ℝ) * c e) ≤ ∑ e, (n e : ℝ) * c e := by
        refine sum_le_sum fun e _ => ?_
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle e)) (hc e)
      _ = (∑ e, c e) - (∑ e ∈ P, c e) + 2 * ∑ e ∈ T, c e := hcost

#print axioms expensive_matching
#print axioms repaired

end Hexagon
