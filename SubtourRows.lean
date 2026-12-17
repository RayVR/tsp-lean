import RankOneCuts

/-!
# Internal edges and total edge count

Set the total edge count of a symmetric nonnegative matrix.
Bound the internal edges of each proper nonempty set.
Singletons eliminate loops. The cuts of singletons force all degrees.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem total_internal_iff (hn : 3 ≤ Fintype.card V)
    (hs : ∀ a b, x a b = x b a) (hx : ∀ a b, 0 ≤ x a b) :
    SubtourFeasible x ↔ objective (fun _ _ => 1) x = Fintype.card V ∧
      ∀ S : Finset V, S.Nonempty → S ≠ univ →
        objective (fun a b => (inside S a b : ℝ)) x ≤ (S.card : ℝ) - 1 := by
  constructor
  · intro h
    refine ⟨by simpa using objective_const h 1,?_⟩
    intro S hS hp
    have he := objective_inside_add_slack h S
    unfold slack at he
    linarith [h.subtour S hS hp]
  rintro ⟨ht,hi⟩
  have hsingle (v : V) : ({v} : Finset V) ≠ univ := by
    intro h
    have hh := congrArg Finset.card h
    simp at hh
    omega
  have hd (v : V) : x v v = 0 := by
    have h := hi {v} (singleton_nonempty v) (hsingle v)
    simp [objective,inside,ite_mul,ite_and] at h
    linarith [hx v v]
  have hc (S : Finset V) (hS : S.Nonempty) (hp : S ≠ univ) : 2 ≤ cutWeight x S := by
    have ha := hi S hS hp
    have hb := hi Sᶜ (nonempty_iff_ne_empty.mpr (mt (compl_eq_empty_iff S).mp hp))
      (mt (compl_eq_univ_iff S).mp hS.ne_empty)
    have he : (fun _ _ : V => (1 : ℝ)) = fun a b =>
        ((inside S a b : ℝ) + (inside Sᶜ a b : ℝ)) + delta S a b := by
      funext a b
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> norm_num [inside,delta,ha,hb]
    rw [he,objective_add,objective_add,objective_delta hs] at ht
    have hk : (S.card : ℝ) + (Sᶜ.card : ℝ) = Fintype.card V := by
      exact_mod_cast card_add_card_compl S
    linarith
  refine ⟨hs,hd,hx,?_,hc⟩
  have hdeg (v : V) : degree x v = ∑ w, x v w := by
    rw [← sum_add_sum_compl {v} (x v)]
    simp [degree,cutWeight,crossWeight,hd]
  have he : (∑ _v : V, (2 : ℝ)) = ∑ v, degree x v := by
    simp only [objective,one_mul] at ht
    simp only [hdeg,sum_const,card_univ,nsmul_eq_mul]
    linarith
  exact fun v => ((sum_eq_sum_iff_of_le
    (fun v _ => hc _ (singleton_nonempty v) (hsingle v))).mp he v (mem_univ v)).symm

def edgeMass (z : V × V → ℝ) (a b : V) : ℝ := z (a,b) + z (b,a)

omit [DecidableEq V] in
theorem edgeMass_cost (c : V → V → ℝ) (hs : ∀ a b, c a b = c b a) (z : V × V → ℝ) :
    objective c (edgeMass z) = ∑ e, c e.1 e.2 * z e := by
  rw [Fintype.sum_prod_type]
  have he : (∑ a, ∑ b, c a b * z (b,a)) = ∑ a, ∑ b, c a b * z (a,b) := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hs]
  simp only [objective,edgeMass,mul_add,sum_add_distrib,he]
  ring

theorem edgeMass_iff (hn : 3 ≤ Fintype.card V) {z : V × V → ℝ} (hz : ∀ e, 0 ≤ z e) :
    SubtourFeasible (edgeMass z) ↔ (∑ e, z e) = Fintype.card V ∧
      ∀ S : Finset V, S.Nonempty → S ≠ univ →
        ∑ e, (inside S e.1 e.2 : ℝ) * z e ≤ (S.card : ℝ) - 1 := by
  have h (S : Finset V) : objective (fun a b => (inside S a b : ℝ)) (edgeMass z) =
      ∑ e, (inside S e.1 e.2 : ℝ) * z e :=
    edgeMass_cost _ (fun a b => by simp [inside,and_comm]) z
  rw [total_internal_iff (x := edgeMass z) hn (by intros; simp [edgeMass,add_comm])
    (fun _ _ => add_nonneg (hz _) (hz _)),edgeMass_cost (fun _ _ : V => 1) (fun _ _ => rfl)]
  simp only [h,one_mul]

#print axioms total_internal_iff
#print axioms edgeMass_iff
end
end HalfCuts
