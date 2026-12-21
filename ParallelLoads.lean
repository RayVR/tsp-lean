import RailMultiplicity
import Mathlib.Data.Sym.Sym2

/-!
# Integer loads on parallel edges

Each copy uses one slot for its unordered endpoint pair.
This assignment preserves all cuts of each member.
-/

namespace RailBridge.Subdivision

open Finset TourCertificate FractionalCuts CutObjectives

/-- Assign integer demands to slots when total capacity is sufficient. -/
theorem slots {J E : Type} [Fintype J] [Fintype E]
    (d : J → ℕ) (c : E → ℕ) (h : ∑ j, d j ≤ ∑ e, c e) :
    ∃ a : J → E → ℕ, (∀ j, ∑ e, a j e = d j) ∧ ∀ e, ∑ j, a j e ≤ c e := by
  classical
  have hcard : Fintype.card (Σ j, Fin (d j)) ≤ Fintype.card (Σ e, Fin (c e)) := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using h
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
  let a (j : J) (e : E) := ∑ i : Fin (d j), if (φ ⟨j,i⟩).1 = e then 1 else 0
  refine ⟨a, ?_, ?_⟩
  · intro j
    unfold a
    rw [sum_comm]
    simp
  intro e
  have hsum : (∑ j, a j e) =
      (univ.filter fun i => (φ i).1 = e).card := by
    rw [card_filter, Fintype.sum_sigma]
  rw [hsum]
  let T := univ.filter fun i : Σ e, Fin (c e) => i.1 = e
  have ht : T.card = c e := by
    unfold T
    rw [card_filter, Fintype.sum_sigma]
    rw [sum_eq_single_of_mem e (mem_univ e)]
    · simp
    intro x _ hne
    simp [hne]
  exact (card_le_card_of_injOn (t := T) φ
    (fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    φ.injective.injOn).trans ht.le

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] in
private theorem pair_indicator (u v a b : V) (h : a ≠ b) :
    edgeUse u v a b = if s(a,b) = s(u,v) then 1 else 0 := by
  unfold edgeUse
  by_cases h₁ : a = u ∧ b = v
  · obtain ⟨rfl,rfl⟩ := h₁
    simp [h]
  simp [Sym2.eq_iff, h₁]

omit [Fintype V] in
theorem assign_pairs {J : Type} [Fintype J]
    (g : E → V × V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (c : E → ℕ) (d : J → V → V → ℕ) (hs : ∀ j u v, d j u v = d j v u)
    (hb : ∀ u v, (∑ j, d j u v) ≤ ∑ e, c e * edgeUse u v (g e).1 (g e).2) :
    ∃ a : J → E → ℕ, (∀ e, ∑ j, a j e ≤ c e) ∧
      ∀ j u v, d j u v = ∑ e, a j e * edgeUse u v (g e).1 (g e).2 := by
  let D (j : J) : Sym2 V → ℕ := Sym2.lift ⟨d j,hs j⟩
  let edge (e : E) := s((g e).1, (g e).2)
  let C (z : Sym2 V) (e : E) := if edge e = z then c e else 0
  have hcap (z : Sym2 V) : (∑ j, D j z) ≤ ∑ e, C z e := by
    induction z using Sym2.ind with
    | _ u v =>
      simpa only [D, Sym2.lift_mk, C, edge, pair_indicator _ _ _ _ (hg _),
        mul_ite, mul_one, mul_zero] using hb u v
  choose a ha hb' using fun z => slots _ _ (hcap z)
  refine ⟨fun j e => a (edge e) j e, fun e => ?_, fun j u v => ?_⟩
  · simpa only [C, if_true] using hb' (edge e) e
  change D j s(u, v) = _
  rw [← ha s(u,v) j]
  apply sum_congr rfl
  intro e _
  rw [pair_indicator _ _ _ _ (hg e)]
  by_cases he : edge e = s(u,v)
  · change _ = a (edge e) j e * (if edge e = s(u,v) then 1 else 0)
    rw [if_pos he, mul_one, he]
  have hz := (single_le_sum (s := univ) (f := fun j => a s(u,v) j e)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (hb' s(u,v) e)
  rw [if_neg he, mul_zero]
  exact Nat.eq_zero_of_le_zero (by simpa only [C, if_neg he] using hz)

/-- The merger of parallel edges preserves the feasible walk budgets.
The individual capacities must be integral at the chosen scale. -/
theorem walk_budget_iff_edge_loads {m : ℕ} {C : ℝ} {x : V → V → ℝ}
    (hx : SubtourFeasible x) (g : E → V × V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (B : E → ℕ)
    (hcost : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      C * objective c x = ∑ e, (B e : ℝ) * c (g e).1 (g e).2) :
    WalkPacking x m C ↔
    ∃ a : Fin m → E → ℕ, (∀ e, ∑ j, a j e ≤ B e) ∧
      ∀ j z, PathSubtour.Nonconstant z →
        let n := ∑ e, if z (g e).1 ≠ z (g e).2 then a j e else 0
        2 ≤ n ∧ Even n := by
  have heq (u v : V) : C * x u v =
      ((∑ e, B e * edgeUse u v (g e).1 (g e).2 : ℕ) : ℝ) := by
    have h := hcost (edgeInd u v) (edgeInd_symm u v)
    rw [objective_edge_value hx.symm] at h
    simpa [edgeInd, edgeUse] using h
  have hcut (a : E → ℕ) (z : V → Bool) :
      railCut (fun u v => ∑ e, a e * edgeUse u v (g e).1 (g e).2) z =
        ∑ e, if z (g e).1 ≠ z (g e).2 then a e else 0 := by
    rw [railCut_edge_sum (fun e => (g e).1) (fun e => (g e).2)]
    apply sum_congr rfl
    intro e _
    cases z (g e).1 <;> cases z (g e).2 <;> simp
  constructor
  · rintro ⟨d,hs,hc,hb⟩
    have hcap (u v : V) :
        (∑ j, d j u v) ≤ ∑ e, B e * edgeUse u v (g e).1 (g e).2 := by
      have h := hb u v
      rw [heq] at h
      exact_mod_cast h
    obtain ⟨a,ha,hd⟩ := assign_pairs g hg B d hs hcap
    refine ⟨a,ha,fun j z hz => ?_⟩
    have h := hc j z hz
    rw [show d j = _ from funext fun u => funext (hd j u), hcut] at h
    exact h
  rintro ⟨a,ha,hc⟩
  refine ⟨fun j u v => ∑ e, a j e * edgeUse u v (g e).1 (g e).2, ?_, ?_, ?_⟩
  · intro j u v
    exact sum_congr rfl fun e _ => by rw [edgeUse_comm]
  · intro j z hz
    rw [hcut]
    exact hc j z hz
  intro u v
  rw [heq, Nat.cast_le, sum_comm]
  exact sum_le_sum fun e _ => by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (ha e)

#print axioms walk_budget_iff_edge_loads

end RailBridge.Subdivision
