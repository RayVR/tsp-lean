import CriticalCuts
import LevelTrade

/-!
# Necessary rates of critical edges

If a row has positive deficit, at least one color is disconnected.
The fraction of critical edges is at most the indicator of this event.
This gives a strict improvement over a direct count of boundaries.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → Option V × Option V} {p : I → ℝ} {x : I → E → Bool}
    {P : Finset E}

/-- The bound uses the same representatives in every row. -/
theorem critical_mean (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V))
    (o : V) (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, Parity g (x i)) (hP : P.Nonempty)
    (r : Finset V → V) (hr : ∀ B ∈ (clusters (interior g o) (univ \ P) univ).parts, r B ∈ B) :
    let Q := clusters (interior g o) (univ \ P) univ
    3 * P.card * (∑ i, p i * ∑ b, (repairRank (interior g o) (color (x i) b) P : ℝ)) ≤
      ((P.card : ℝ) - 1) * (∑ i, p i * (criticalEdges (interior g o) (x i) P).card) +
        P.card * ∑ B ∈ Q.parts.filter (fun B => B.card = 1), monoMass p x (star g (some (r B))) := by
  intro Q
  let S := Q.parts.filter fun B => B.card = 1
  let d (i) := ∑ b, repairRank (interior g o) (color (x i) b) P
  let c (i) := (criticalEdges (interior g o) (x i) P).card
  let z (i) (B) := ∃ b, ∀ e ∈ star g (some (r B)), x i e = b
  let m (i) := (S.filter (z i)).card
  choose a ha using fun v : V => card_pos.mp (show 0 < (star g (some v)).card by rw [hg.degree]; decide)
  have hrow (i) : d i = 0 ∨ 3 * d i + 1 ≤ c i + m i := by
    refine (row_critical hg h6 hn o (hx i) P r hr a ha).imp_right fun h => ?_
    refine h.trans (Nat.add_le_add_left (card_le_card ?_) _)
    intro B hB
    obtain ⟨hb,h1,hm⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,h1⟩,_,hm⟩
  have hsize : (1:ℝ) ≤ P.card := by exact_mod_cast card_pos.mpr hP
  have h (i) : 3 * P.card * (d i : ℝ) ≤ ((P.card : ℝ) - 1) * c i + P.card * (m i : ℝ) := by
    rcases hrow i with h|h
    · rw [h,Nat.cast_zero,mul_zero]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hsize) (by positivity)) (by positivity)
    have hc : (c i : ℝ) ≤ P.card := by exact_mod_cast card_le_card (filter_subset _ _)
    have hd : 3 * (d i : ℝ) + 1 ≤ c i + (m i : ℝ) := by exact_mod_cast h
    linarith only [hc,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) P.card)]
  have hm : (∑ B ∈ S, monoMass p x (star g (some (r B)))) = ∑ i, p i * (m i : ℝ) := by
    unfold monoMass
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      change (∑ B ∈ S, if z i B then p i else 0) = _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [hm]
  simp only [← Nat.cast_sum]
  change 3 * P.card * (∑ i, p i * (d i : ℝ)) ≤ ((P.card : ℝ) - 1) *
    (∑ i, p i * (c i : ℝ)) + P.card * ∑ i, p i * (m i : ℝ)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    simpa only [mul_add,mul_left_comm (p i)] using mul_le_mul_of_nonneg_left (h i) (hp i)

#print axioms critical_mean

/-- A deficit above one sixth requires many critical edges.
The term u accounts for the constant in the singleton allowance. -/
theorem critical_lower (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V))
    (o : V) (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, Parity g (x i)) (hP : P.Nonempty)
    (hD : P.card / (6:ℝ) < ∑ i, p i * ∑ b, (repairRank (interior g o) (color (x i) b) P : ℝ))
    {a u : ℝ} (hu : 0 ≤ u)
    (hm : let Q := clusters (interior g o) (univ \ P) univ
      ∃ r : Finset V → V, (∀ B ∈ Q.parts, r B ∈ B) ∧
        (∑ B ∈ Q.parts, monoMass p x (star g (some (r B)))) ≤ (1/2 - a) * P.card + a - u) :
    a * P.card + u < ∑ i, p i * (criticalEdges (interior g o) (x i) P).card := by
  let Q := clusters (interior g o) (univ \ P) univ
  obtain ⟨r,hr,hm⟩ := hm
  have hm' := le_trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun B : Finset V => B.card = 1) Q.parts) (by
      intro B _ _
      exact sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl)) hm
  have h := critical_mean hg h6 hn o hp hx hP r hr
  dsimp only at h
  have hsize : (1:ℝ) ≤ P.card := by exact_mod_cast card_pos.mpr hP
  have hpos : 0 < 3 * (P.card : ℝ) := by linarith
  by_contra! hle
  linarith only [hu, mul_lt_mul_of_pos_left hD hpos, h,
    mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) P.card),
    mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hsize)]

variable {J : Type} [Fintype J] {w : E → ℝ} {c : (E → Bool) → ℝ}
    {ρ : ℝ} {H : I → Finset E} {r : Fin 4 → E} {s : Fin 4} {l : ℝ}
    {q : J → ℝ} {y : J → E → Bool}

namespace BalancedTest

variable (h : BalancedTest g none r s w c ρ p x H) (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card (Option V)) (o : V)
include h hg h6 hn o

/-- At every nonempty level the mean number of critical edges
exceeds one third of the number of paid edges. -/
theorem level_critical
    (hs : ∀ v : V, ∃ d ∈ star g (some v), ∃ e ∈ star g (some v), 2/3 ≤ sep p x d e)
    (hl : 0 ≤ l) (he : ∀ e, e ∈ P ↔ l < w e) (hP : P.Nonempty) :
    P.card / (3:ℝ) < ∑ i, p i * (criticalEdges (interior g o) (x i) P).card := by
  letI : Nonempty V := ⟨o⟩
  have hd := h.level_eq (interior_connected hg o)
    (fun _ => ⟨away_of_interior,fun hy => hy.interior o⟩) hl he
  rw [show P.card / (3:ℝ) = (1 / 3:ℝ) * P.card + 0 by ring]
  refine critical_lower hg h6 hn o h.mass.1 h.even hP ?_ le_rfl ?_
  · rw [hd]
    have hp : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hP
    linarith only [mul_lt_mul_of_pos_right h.high hp]
  intro Q
  let v (B : Finset V) := if hB : B ∈ Q.parts then (Q.nonempty_of_mem_parts hB).choose else o
  refine ⟨v,fun B hB => by simp only [v,dif_pos hB]; exact (Q.nonempty_of_mem_parts hB).choose_spec,?_⟩
  have hm (B : Finset V) : monoMass p x (star g (some (v B))) ≤ 1/3 := by
    obtain ⟨d,hd,e,he,hde⟩ := hs (v B)
    have hc := monoMass.sep_le (x := x) (Q := star g (some (v B))) h.mass.1 h.mass.2
      (d := d) (e := e) fun _ _ heq => (heq d hd).trans (heq e he).symm
    linarith only [hc,hde]
  refine (sum_le_sum fun B _ => hm B).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hq : 2 * ((Q.parts.card : ℝ) - 1) ≤ P.card := free_part_count hg o P
  linarith only [hq]

/-- A new distribution of nonpositive total charge must have a
level of high critical mass. Two exceptions of size one sixth are
permitted when one other star has zero monochrome probability. -/
theorem alternative_critical (hq : q ∈ stdSimplex ℝ J) (hy : ∀ j, Parity g (y j))
    (hr : RootMass s q (fun j => cutState (y j ∘ r)))
    (hc : (∑ j, q j * c (y j)) ≤ 0)
    (hm : ∀ Q : Finpartition (univ : Finset V),
      ∃ v : Finset V → V, (∀ B ∈ Q.parts, v B ∈ B) ∧
        6 * (∑ B ∈ Q.parts, monoMass q y (star g (some (v B)))) ≤ Q.parts.card + (1:ℝ)) :
    ∃ (l : ℝ) (P : Finset E), 0 ≤ l ∧ (∀ e, e ∈ P ↔ l < w e) ∧ P.Nonempty ∧
      (5 * P.card + 1) / (12:ℝ) < ∑ j, q j * (criticalEdges (interior g o) (y j) P).card := by
  letI : Nonempty V := ⟨o⟩
  obtain ⟨l,P,hl,he,hP,hd⟩ := h.alternative_rank (interior_connected hg o)
    (fun _ => ⟨away_of_interior,fun hy => hy.interior o⟩) hq hy hr
  refine ⟨l,P,hl,he,hP,?_⟩
  rw [show (5 * P.card + 1) / (12:ℝ) = 5/12 * P.card + 1/12 by ring]
  refine critical_lower hg h6 hn o hq.1 hy hP ?_ (by norm_num) ?_
  · have hp : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hP
    have hβ : 1/6 < ρ - (∑ j, q j * c (y j))/6 := by linarith only [h.high,hc]
    exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_right hβ hp]) hd
  intro Q
  obtain ⟨v,hv,hv'⟩ := hm Q
  refine ⟨v,hv,?_⟩
  have hq : 2 * ((Q.parts.card : ℝ) - 1) ≤ P.card := free_part_count hg o P
  linarith only [hq,hv']

end BalancedTest

#print axioms BalancedTest.level_critical
#print axioms BalancedTest.alternative_critical

end
end RailBridge.Paired
