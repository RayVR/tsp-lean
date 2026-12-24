import ManyPairs.ExchangeRows
import Prescribed.Charge

/-!
# Exact minimum charge at each star
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped symmDiff Classical
noncomputable section

variable {I : Type} [Fintype I] {d : I → ℕ}

/-- These two lower bounds hold for every list of degrees.
A list without both zero and four attains the larger bound. -/
theorem port_minimum (he : ∀ i, Even (d i)) (hm : ∀ i, d i ≤ 4) :
    let D := ∑ i, d i
    let N := Fintype.card I
    let C := ∑ i, portCharge (d i)
    max (6 * N - 3 * D) (2 * D - 4 * N) ≤ 2 * C ∧
    ((∀ i j, d i = 0 → d j ≠ 4) → max (6 * N - 3 * D) (2 * D - 4 * N) = 2 * C) := by
  intro D N C
  have hcases (i) : d i = 0 ∨ d i = 2 ∨ d i = 4 := by
    obtain ⟨k,hk⟩ := he i
    have := hm i
    omega
  have hsum : 2 * C + 3 * D = ∑ i, (2 * portCharge (d i) + 3 * d i) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hsum' : 2 * C + 4 * N = ∑ i, (2 * portCharge (d i) + 4) := by
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_comm _ 4]
  have hN : 6 * N = ∑ _i : I, 6 := by rw [sum_const,card_univ,smul_eq_mul,mul_comm]
  have hD : 2 * D = ∑ i, 2 * d i := by rw [← mul_sum]
  have ha : 6 * N ≤ 2 * C + 3 * D := by
    rw [hsum,hN]
    refine sum_le_sum fun i _ => ?_
    rcases hcases i with h|h|h <;> simp [h,portCharge]
  have hb : 2 * D ≤ 2 * C + 4 * N := by
    rw [hsum',hD]
    refine sum_le_sum fun i _ => ?_
    rcases hcases i with h|h|h <;> simp [h,portCharge]
  refine ⟨by omega,?_⟩
  intro hbal
  by_cases hz : ∃ i, d i = 0
  · obtain ⟨i,hi⟩ := hz
    have ha : 6 * N = 2 * C + 3 * D := by
      rw [hsum,hN]
      refine sum_congr rfl fun j _ => ?_
      have hd := hbal i j hi
      rcases hcases j with h|h|h
      · simp [h,portCharge]
      · simp [h,portCharge]
      · exact (hd h).elim
    omega
  · have hb : 2 * D = 2 * C + 4 * N := by
      rw [hsum',hD]
      refine sum_congr rfl fun i _ => ?_
      rcases (hcases i).resolve_left (fun h => hz ⟨i,h⟩) with h|h <;> simp [h,portCharge]
    omega

#print axioms port_minimum

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X : I → Finset E} {v : V}

omit [Fintype V] in
/-- The mean charge is at most one exactly on the stated degree interval
after an exchange gives balanced rows. -/
theorem balance_charge (he : ∀ i, EvenState g (X i)) (hd : (star g v).card ≤ 4)
    (hb : ∀ i j, (X i ∩ star g v).card = 0 → (X j ∩ star g v).card ≠ 4) :
    (∑ i, portCharge (X i ∩ star g v).card) ≤ Fintype.card I ↔
    4 * Fintype.card I ≤ 3 * ∑ i, (X i ∩ star g v).card ∧
      (∑ i, (X i ∩ star g v).card) ≤ 3 * Fintype.card I := by
  have h := (port_minimum (d := fun i => (X i ∩ star g v).card)
    (fun i => CycleMidpoint.degree_even (he i) v)
    (fun i => (card_le_card inter_subset_right).trans hd)).2 hb
  omega

/-- All vertices attain their minimum charge on the same list.
Every vertex with mean degree at least two occurs in each row of this list. -/
theorem minimum_charges (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4) (hx : ∀ i, EvenState g (X i)) :
    ∃ Y : I → Finset E,
      (∀ i, EvenState g (Y i)) ∧
      (∀ e, (∑ i, if e ∈ Y i then 1 else 0 : ℕ) =
        ∑ i, if e ∈ X i then 1 else 0) ∧
      ∀ v, let D := ∑ i, (X i ∩ star g v).card
           let N := Fintype.card I
           2 * (∑ i, portCharge (Y i ∩ star g v).card) =
            max (6 * N - 3 * D) (2 * D - 4 * N) ∧
           (2 * N ≤ D → ∀ i, (Y i ∩ star g v).Nonempty) := by
  obtain ⟨Y,hY,hc,hbal⟩ := balance_rows hl hd hx
  refine ⟨Y,hY,hc,?_⟩
  intro v D N
  have hdv : D = ∑ i, (Y i ∩ star g v).card := by
    unfold D
    rw [sum_inter_counts,sum_inter_counts,sum_congr rfl fun e _ => hc e]
  rw [hdv]
  exact ⟨((port_minimum (d := fun i => (Y i ∩ star g v).card)
    (fun i => CycleMidpoint.degree_even (hY i) v)
    (fun i => (card_le_card inter_subset_right).trans (hd v))).2 (hbal v)).symm,
    covered_of_balance hY (hd v) (hbal v)⟩

#print axioms balance_charge
#print axioms minimum_charges

end
end RailBridge.Paired
