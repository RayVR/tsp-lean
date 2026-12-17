import SubtourMoments

namespace TourMoments
open Finset LiftedSubtour LiteralLifting
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A support moment is one when all selected edges have value one. -/
def moment (x : V → V → ℝ) (S : Finset (V × V)) : ℝ :=
  if ∀ e ∈ S, x e.1 e.2 = 1 then 1 else 0

@[simp] theorem moment_empty (x : V → V → ℝ) : moment x ∅ = 1 := by
  simp [moment]

theorem moment_insert_one {x : V → V → ℝ} (h01 : ∀ u v, x u v = 0 ∨ x u v = 1)
    (S : Finset (V × V)) (u v : V) :
    moment x (insert (u,v) S) = moment x S * x u v := by
  rcases h01 u v with huv | huv
  · rw [huv,mul_zero]
    norm_num [moment,huv]
  · rw [huv,mul_one]
    simp [moment,huv]

/-- A zero-one feasible point gives valid signed moments at each level. -/
theorem signed {x : V → V → ℝ} (hx : feasible 1 x)
    (h01 : ∀ u v, x u v = 0 ∨ x u v = 1) (d : ℕ) :
    Signed d (moment x) := by
  have hpos : ∀ S : Finset (V × V), S.card ≤ d →
      feasible (moment x S) (fun u v => moment x (insert (u,v) S)) := by
    intro S _
    by_cases hS : ∀ e ∈ S, x e.1 e.2 = 1
    · have hm : moment x S = 1 := if_pos hS
      simp only [moment_insert_one h01,hm,one_mul]
      exact hx
    · have hm : moment x S = 0 := if_neg hS
      have hins (u v : V) : moment x (insert (u,v) S) = 0 := by
        rw [moment_insert_one h01,hm,zero_mul]
      simp only [hm,hins]
      exact feasible_zero
  refine ⟨moment_empty x,fun S N hbudget => ?_⟩
  apply feasible_eval (moment x) d (fun e => {e})
  · intro e
    rcases e with ⟨u,v⟩
    rcases h01 u v with huv | huv
    · exact Or.inr (Or.inl (fun T _ => by
        rw [moment_insert_one h01,huv,mul_zero]))
    · exact Or.inl (fun T _ => by
        rw [moment_insert_one h01,huv,mul_one])
  · exact hpos
  · exact hbudget

open FractionalCuts CutObjectives SelectedCutTours TSPRealTours

theorem cut_pair {x : V → V → ℝ} (hx : SubtourFeasible x) {u v : V} (hne : u ≠ v) :
    cutWeight x {u,v} = 4 - 2 * x u v := by
  have hu := hx.row_sum u
  have hv := hx.row_sum v
  rw [← sum_add_sum_compl {u,v}] at hu hv
  simp only [sum_insert (show u ∉ ({v} : Finset V) by simp [hne]),sum_singleton,
    hx.diag_zero,hx.symm v u] at hu hv
  rw [cutWeight,crossWeight,sum_insert (by simp [hne]),sum_singleton]
  linarith

theorem feasible_of_box {x : V → V → ℝ} (hx : SubtourFeasible x) (hb : ∀ u v, x u v ≤ 1) :
    feasible 1 x := by
  refine ⟨zero_le_one,hx.nonneg,hb,hx.symm,hx.diag_zero,fun u => by simpa using hx.row_sum u,?_⟩
  intro f hf
  let U := univ.filter fun u => f u = true
  have hmem (u) : decide (u ∈ U) = f u := by simp [U]
  have hsub : 2 ≤ cutWeight x U := by
    obtain ⟨a,b,hab⟩ := hf
    apply hx.subtour
    · by_contra hem
      have he := not_nonempty_iff_eq_empty.mp hem
      apply hab
      simp only [← hmem,he]
      simp
    · intro he
      apply hab
      simp only [← hmem,he]
      simp
  rw [← objective_delta hx.symm] at hsub
  simpa only [mul_one,objective,delta,hmem,ite_mul,one_mul,zero_mul,sum_filter] using hsub

/-- A tour on three or more cities has zero-one edge values.
Its signed moments keep all cuts and all symmetric costs. -/
theorem exists_signed_tour_point (hcard : 3 ≤ Fintype.card V)
    {r : V} {l : List V} (ht : IsTour r l) :
    ∃ x : V → V → ℝ,
      (∀ u v, x u v = 0 ∨ x u v = 1) ∧
      (∀ d, Signed d (moment x)) ∧
      (∀ P, cutWeight x P = (crossing (fun v => decide (v ∈ P)) r l r : ℝ)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        objective c x = pathCost c r l r := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,hx,hcut,hobj⟩ := tour_point ht
  have h01 (u v : V) : x u v = 0 ∨ x u v = 1 := by
    by_cases h : u = v
    · exact Or.inl (h ▸ hx.diag_zero v)
    have hp : ({u,v} : Finset V) ≠ univ := by
      intro he
      have h' := congrArg Finset.card he
      simp [h] at h'
      omega
    have hl := hx.subtour _ (insert_nonempty u {v}) hp
    have hc := hcut {u,v}
    rw [cut_pair hx h] at hl hc
    rw [closed_crossing] at hc
    let k := up (fun i => decide (i ∈ ({u,v} : Finset V))) r l r
    have he : 4 - 2*x u v = 2*(k : ℝ) := by exact_mod_cast hc
    have hlow : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ (k : ℝ) by linarith)
    have hhigh : k ≤ 2 := by
      exact_mod_cast (show (k : ℝ) ≤ 2 by linarith [hx.nonneg u v])
    rcases (show k = 1 ∨ k = 2 by omega) with h'|h' <;> rw [h'] at he <;>
      norm_num at he
    · right; linarith
    · left; linarith
  have hb : ∀ u v, x u v ≤ 1 := by
    intro u v
    rcases h01 u v with he|he <;> simp [he]
  exact ⟨x,h01,signed (feasible_of_box hx hb) h01,hcut,hobj⟩

#print axioms exists_signed_tour_point
#print axioms signed
end
end TourMoments
