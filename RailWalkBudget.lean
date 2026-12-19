import RailCutTest
import RailOmission
import SharedRailStep

/-!
# The cut around a complete rail limits omissions

Each member crosses the cut two or more times.
An omission requires two more uses. Thus the total budget of 8k
on this cut permits at most k members with an omission.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}

/-- A list of m connected spanning even edge tables with total use at most C times x.
Positive even cut counts express connectivity and even degree. -/
def WalkPacking {V : Type} [Fintype V] (x : V → V → ℝ) (m : ℕ) (C : ℝ) : Prop :=
  ∃ f : Fin m → V → V → ℕ,
    (∀ j u v, f j u v = f j v u) ∧
    (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (f j) g ∧ Even (railCut (f j) g)) ∧
    (∀ u v, ((∑ j, f j u v : ℕ) : ℝ) ≤ C * x u v)

/-- The four-thirds budget for a list of 3k walks. -/
def WalkBudget {V : Type} [Fintype V] (x : V → V → ℝ) (k : ℕ) : Prop :=
  WalkPacking x (3 * k) (4 * k)

theorem walk_budget_scale {V : Type} [Fintype V] (x : V → V → ℝ) (k : ℕ) :
    WalkBudget x k ↔ WalkPacking x (3 * k) (2 * ((2 * k : ℕ) : ℝ)) := by
  unfold WalkBudget
  rw [show 2 * ((2 * k : ℕ) : ℝ) = 4 * k by push_cast; ring]

theorem shore_budget (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : Value r R x)
    (f : Fin (3 * k) → City I n → City I n → ℕ)
    (hb : ∀ u v, ((∑ j, f j u v : ℕ) : ℝ) ≤ 4 * k * x u v) (i : I) :
    (∑ j, railCut (f j) (fun u => decide (u.1 = i))) ≤ 8 * k := by
  let S := univ.filter fun u : City I n => u.1 = i
  have hc : univ.filter (fun u : City I n => decide (u.1 = i) = false) = Sᶜ := by
    ext u
    simp [S]
  have hs : univ.filter (fun u : City I n => decide (u.1 = i) = true) = S := by
    simp [S]
  have h : (∑ j, ∑ u ∈ S, ∑ v ∈ Sᶜ, (f j u v : ℝ)) ≤ 8 * (k : ℝ) := by
    calc
      _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, ((∑ j, f j u v : ℕ) : ℝ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        rw [sum_comm]
        simp
      _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, 4 * k * x u v :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => hb u v
      _ = 4 * k * cutWeight x S := by simp only [cutWeight, crossWeight, mul_sum]
      _ = _ := by rw [rail_shore_weight hR hv hx]; ring
  simp only [railCut, hs, hc]
  exact_mod_cast h

theorem omission_count (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : Value r R x)
    (f : Fin (3 * k) → City I n → City I n → ℕ)
    (hf : ∀ j u v, f j u v = f j v u)
    (hs : ∀ j u v, 0 < f j u v → 0 < x u v)
    (hc : ∀ j g, PathSubtour.Nonconstant g →
      2 ≤ railCut (f j) g ∧ Even (railCut (f j) g))
    (hb : ∀ u v, ((∑ j, f j u v : ℕ) : ℝ) ≤ 4 * k * x u v) (i : I) :
    (univ.filter fun j => ∃ s : Fin n, f j (i, s.castSucc) (i, s.succ) = 0).card ≤ k := by
  have ho (j) := rail_omission hR hv hx (f j) (hf j) (hs j)
    (fun g hg => (hc j g hg).1) i
  have hh := (sum_le_sum (s := univ) fun j _ => ho j).trans (shore_budget hR hx hv f hb i)
  rw [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at hh
  omega

theorem cover_of_walk_budget (hn : 2 ≤ n) (hk : k < n) (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (hx : SubtourFeasible x) (hv : Value r R x)
    (hw : WalkBudget x k) : Cover R k := by
  obtain ⟨f, hf, hc, hb⟩ := hw
  have hs (j u v) (h : 0 < f j u v) : 0 < x u v := by
    have hp := h.trans_le (single_le_sum (f := fun t => f t u v)
      (fun _ _ => Nat.zero_le _) (mem_univ j))
    have hpos : 0 < ((∑ t, f t u v : ℕ) : ℝ) := by exact_mod_cast hp
    exact pos_of_mul_pos_right (hpos.trans_le (hb u v)) (by positivity)
  let a := fun j i (s : Fin n) => f j (i, s.castSucc) (i, s.succ)
  apply cover_of_omissions hk a
  · intro j
    apply rail_cuts_of_cut_test R hR htri
    intro g hg hcap
    have he := hc j g hg
    unfold railCut at he
    rw [rail_cut_weight hn hv hx (f j) (hf j) (hs j) g hcap] at he
    exact he
  · intro i s
    have he := HalfCuts.subtour_edge_le_one (rail_card r hn) hx
      (show (i, s.castSucc) ≠ (i, s.succ) by simp [Fin.ext_iff])
    have hu := (hb (i, s.castSucc) (i, s.succ)).trans
      (mul_le_of_le_one_right (by positivity) he)
    exact_mod_cast hu
  · exact omission_count hR hx hv f hf hs hc hb

#print axioms cover_of_walk_budget

end
end RailBridge.Subdivision
