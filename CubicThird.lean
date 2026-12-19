import HexagonEdges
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
  have hsum : (∑ j : J, (3 : ℝ) * ∑ e ∈ F j, c e) = ∑ j : J, ∑ e : E, c e := by
    calc
      (∑ j : J, (3 : ℝ) * ∑ e ∈ F j, c e)
          = ∑ j : J, ∑ e : E, if e ∈ F j then 3 * c e else 0 := by
            refine sum_congr rfl fun j _ => ?_
            rw [mul_sum, sum_ite_mem, univ_inter]
      _ = ∑ e : E, ∑ j : J, if e ∈ F j then 3 * c e else 0 := sum_comm
      _ = ∑ e : E, ((univ.filter fun j => e ∈ F j).card : ℝ) * (3 * c e) := by
            refine sum_congr rfl fun e _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ = ∑ e : E, (Fintype.card J : ℝ) * c e := by
            refine sum_congr rfl fun e _ => ?_
            have hfe : (3 : ℝ) * ((univ.filter fun j => e ∈ F j).card : ℝ) =
                (Fintype.card J : ℝ) := by
              exact_mod_cast hf e
            calc
              ((univ.filter fun j => e ∈ F j).card : ℝ) * (3 * c e)
                  = (3 * ((univ.filter fun j => e ∈ F j).card : ℝ)) * c e := by ring
              _ = (Fintype.card J : ℝ) * c e := by rw [hfe]
      _ = (Fintype.card J : ℝ) * ∑ e : E, c e := by rw [mul_sum]
      _ = ∑ j : J, ∑ e : E, c e := by rw [sum_const, card_univ, nsmul_eq_mul]
  by_contra h
  push_neg at h
  have hlt : (∑ j : J, (3 : ℝ) * ∑ e ∈ F j, c e) < ∑ j : J, ∑ e : E, c e :=
    sum_lt_sum_of_nonempty univ_nonempty fun j _ => h j
  exact lt_irrefl _ (hsum ▸ hlt)

theorem repaired {V E : Type} [Fintype E] [DecidableEq E] (w : Wiring V E)
    (P T : Finset E) (hp : ∀ v, ∃! i, w.edge v i ∈ P)
    (ht : RailBridge.Connected w.ends (Pᶜ ∪ T))
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ m : E → ℕ, Walk w m ∧ (∀ v, pair (m ∘ w.edge v) ≠ none) ∧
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
  · intro v hnone
    obtain ⟨i₀, _, huniq⟩ := hp v
    have hne : i₀ + 1 ≠ i₀ := by fin_cases i₀ <;> decide
    have hnotP : w.edge v (i₀ + 1) ∉ P := fun hmem => hne (huniq (i₀ + 1) hmem)
    have hmod : m (w.edge v (i₀ + 1)) % 2 = n (w.edge v (i₀ + 1)) % 2 := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val (hpar (w.edge v (i₀ + 1)))
    have hnodd : n (w.edge v (i₀ + 1)) % 2 = 1 := by
      simp only [n, hnotP, ↓reduceIte]
      split_ifs <;> omega
    have hbound : m (w.edge v (i₀ + 1)) ≤ 2 := hm.bound (w.edge v (i₀ + 1))
    have hm1 : m (w.edge v (i₀ + 1)) = 1 := by omega
    have hne1 : (m ∘ w.edge v) (i₀ + 1) ≠ 1 :=
      (pair_spec (m ∘ w.edge v) (fun i => hm.bound (w.edge v i)) (hm.even v)).1 hnone (i₀ + 1)
    exact hne1 hm1
  · calc
      (∑ e, (m e : ℝ) * c e) ≤ ∑ e, (n e : ℝ) * c e := by
        refine sum_le_sum fun e _ => ?_
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle e)) (hc e)
      _ = (∑ e, c e) - (∑ e ∈ P, c e) + 2 * ∑ e ∈ T, c e := hcost

#print axioms expensive_matching
#print axioms repaired

end Hexagon
