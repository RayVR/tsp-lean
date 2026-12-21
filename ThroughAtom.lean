import InternalJoin

/-!
# Atomic matching without edges in a set

A matching point `Y` has zero weight on pairs in `Q`.
One atomic matching in its mixture has no edge with its two ends in `Q`.
Its cost is equal to or less than `objective c Y / 2`.
-/

namespace OddMatching

open Finset FractionalCuts

/-- Give an atomic edge family that has no edge with its two ends in `Q`.
Its cost is equal to or less than `objective c Y / 2`. -/
theorem through_atom {V : Type} [Fintype V] [DecidableEq V]
    {Y : V → V → ℝ} (hY : Point Y) (Q : V → Prop)
    (hz : ∀ p q, Q p → Q q → Y p q = 0)
    (c : V → V → ℝ) (cs : ∀ i j, c i j = c j i) (cn : ∀ i j, 0 ≤ c i j) :
    ∃ (E : Type) (_ : Fintype E) (d : E → V × V),
      (∀ f : V → ZMod 2, (∑ e, (f (d e).1 + f (d e).2)) = ∑ v, f v) ∧
      (∀ e, Q (d e).1 → ¬ Q (d e).2) ∧
      (∑ e, c (d e).1 (d e).2) ≤ objective c Y / 2 := by
  classical
  obtain ⟨I, _, p, A, hp, h1, hA, hmix⟩ := hY.mixture
  let c' : V → V → ℝ := fun u v => if Q u ∧ Q v then |objective c Y / 2| + 1 else c u v
  have hc's (u v : V) : c' u v = c' v u := by
    dsimp [c']
    by_cases h : Q u ∧ Q v
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2, h'.1⟩, cs u v]
  have hc'n (u v : V) : 0 ≤ c' u v := by
    dsimp [c']
    split_ifs
    · linarith [abs_nonneg (objective c Y / 2)]
    · exact cn u v
  have hobj : objective c' Y = objective c Y := by
    unfold objective
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : Q u ∧ Q v
    · simp [hz u v h.1 h.2]
    · simp [c', h]
  obtain ⟨i, hi⟩ := AverageRepair.exists_le_weighted_average
    (f := fun i => objective c' (A i) / 2) hp h1
  have havg : (∑ j, p j * (objective c' (A j) / 2)) = objective c Y / 2 := by
    simp_rw [← mul_div_assoc, ← sum_div]
    rw [objective_of_mixture hmix c', hobj]
  rw [havg] at hi
  obtain ⟨E, _, d, hpar, hprice⟩ := atom_as_edges (hA i)
  have hce : (∑ e, c' (d e).1 (d e).2) ≤ objective c Y / 2 :=
    (hprice c' hc's).trans_le hi
  have hnoQ (e : E) (h1 : Q (d e).1) (h2 : Q (d e).2) : False := by
    have hle : c' (d e).1 (d e).2 ≤ objective c Y / 2 :=
      (single_le_sum (fun e' _ => hc'n (d e').1 (d e').2) (mem_univ e)).trans hce
    dsimp [c'] at hle
    rw [if_pos ⟨h1, h2⟩] at hle
    linarith [le_abs_self (objective c Y / 2)]
  refine ⟨E, inferInstance, d, hpar, hnoQ, ?_⟩
  refine le_trans (le_of_eq ?_) hce
  exact sum_congr rfl fun e _ => by
    dsimp [c']
    rw [if_neg fun h => hnoQ e h.1 h.2]

#print axioms through_atom

end OddMatching
