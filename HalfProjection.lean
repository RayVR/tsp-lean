import HalfPerimeter
import TripleStrength

/-!
# All half-integral cuts on a triple projection

Three set rows give a minimum total slack of one. For one or two rows
use the parity of the three edge coefficients on each triangle.
The majority masses approximate the two set sizes. Opposite parities
give a minimum difference of one.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}
variable (hu : TripleWeights U)
include hu

private theorem penalty_value (L : List (Finset V)) (h : V → ℕ) (b : ℕ) :
    payment U (perimeter L h b) = 6 * objective (penalty L h b) (used U) := by
  unfold perimeter
  rw [payment_add,hu.bounds.1.arms,payment_joined,hu.joined_eq]
  ring

omit hu [DecidableEq V] in
private theorem payment_sub (D E : V → V → V → ℝ) :
    payment U (fun v a b => D v a b - E v a b) = payment U D - payment U E := by
  simp only [payment,sub_mul,sum_sub_distrib]

private theorem empty_bound (hn : 3 ≤ Fintype.card V) (h : V → ℕ) (b : ℕ)
    (ho : Odd (rhs [] h b)) :
    1 ≤ objective (penalty [] h b) (used U) := by
  have hb : Odd b := by
    simp only [rhs,List.map_nil,List.sum_nil,add_zero,Nat.odd_iff] at ho ⊢
    rw [Nat.add_mod,Nat.mul_mod b] at ho
    have hm := Nat.mod_two_eq_zero_or_one (Fintype.card V)
    rcases hm with hm|hm <;> rw [hm] at ho <;> omega
  have he : payment U (fun _ _ _ => 1) ≤ payment U (perimeter [] h b) :=
    hu.bounds.1.pay_mono fun v a d _ => empty_perimeter h b hb v a d
  rw [payment_one hu,penalty_value hu] at he
  linarith [show (3:ℝ) ≤ Fintype.card V by exact_mod_cast hn]

private theorem flip_side (S : Finset V) (hs : large S) (b : ℕ) :
    ∃ A : Finset V, large A ∧ A.card = (if Odd b then Sᶜ.card else S.card) ∧
      slack (used U) A = slack (used U) S ∧
      ∀ v a d, major A v a d = (if Odd b then 1 - major S v a d else major S v a d) := by
  by_cases hb : Odd b
  · refine ⟨Sᶜ,⟨hs.2,by simpa using hs.1⟩,by simp [hb],?_,fun v a d => ?_⟩
    · rw [slack,slack,cutWeight_compl hu.symmetric]
    · rw [major_compl,if_pos hb]
  exact ⟨S,hs,by simp [hb],rfl,fun _ _ _ => by rw [if_neg hb]⟩

private theorem single (S : Finset V) (hs : large S) (h : V → ℕ) (b : ℕ) :
    1 ≤ slack (used U) S + objective (penalty [S] h b) (used U) := by
  obtain ⟨A,ha,_,he,hp⟩ := flip_side hu S hs b
  have hm : payment U (major A) ≤ payment U (perimeter [S] h b) :=
    hu.bounds.1.pay_mono fun v a d _ => by rw [hp]; exact single_perimeter S h b v a d
  rw [penalty_value hu] at hm
  have hv := (abs_le.mp (major_deviation hu A ha)).1
  rw [he] at hv
  linarith [show (2:ℝ) ≤ A.card by exact_mod_cast ha.1]

omit hu in
private theorem sizes_differ (S T : Finset V) (hs : large S) (ht : large T)
    (h : V → ℕ) (b : ℕ) (ho : Odd (rhs [S,T] h b)) :
    S.card ≠ (if Odd b then Tᶜ.card else T.card) := by
  have h1 := hs.1
  have h2 := ht.1
  simp only [rhs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Nat.odd_iff] at ho ⊢
  rw [Nat.add_mod,Nat.add_mod (b * _),Nat.mul_mod b] at ho
  have := card_add_card_compl T
  split
  · rename_i hb
    rw [hb,one_mul] at ho
    omega
  · rename_i hb
    rw [show b % 2 = 0 by omega,zero_mul] at ho
    omega

private theorem pair_bound (S T : Finset V) (hs : large S) (ht : large T)
    (h : V → ℕ) (b : ℕ) (ho : Odd (rhs [S,T] h b)) :
    1 ≤ slack (used U) S + slack (used U) T + objective (penalty [S,T] h b) (used U) := by
  obtain ⟨A,ha,hcard,he,hp⟩ := flip_side hu T ht b
  have hn : S.card ≠ A.card := by rw [hcard]; exact sizes_differ S T hs ht h b ho
  have hp' (v a d : V) : |major S v a d - major A v a d| ≤ perimeter [S,T] h b v a d :=
    by rw [hp]; exact pair_perimeter S T h b v a d
  have hm : payment U (fun v a d => major S v a d - major A v a d) ≤
      payment U (perimeter [S,T] h b) := hu.bounds.1.pay_mono fun v a d _ =>
    (le_abs_self _).trans (hp' v a d)
  have hm' : payment U (fun v a d => major A v a d - major S v a d) ≤
      payment U (perimeter [S,T] h b) := hu.bounds.1.pay_mono fun v a d _ => by
    rw [← neg_sub]
    exact (neg_le_abs _).trans (hp' v a d)
  rw [payment_sub,penalty_value hu] at hm hm'
  have hv := abs_le.mp (major_deviation hu A ha)
  rw [he] at hv
  have hv' := abs_le.mp (major_deviation hu S hs)
  rcases lt_or_gt_of_ne hn with hl|hl
  · linarith [show (S.card : ℝ) + 1 ≤ A.card by exact_mod_cast hl]
  · linarith [show (A.card : ℝ) + 1 ≤ S.card by exact_mod_cast hl]

private theorem slack_nonneg (L : List (Finset V)) (hl : ∀ S ∈ L, large S) :
    0 ≤ (L.map (slack (used U))).sum := by
  refine List.sum_nonneg fun z hz => ?_
  obtain ⟨S,hs,rfl⟩ := List.mem_map.mp hz
  linarith [hu.cut_slack S (hl S hs)]

/-- A single symmetric triple projection satisfies each half-integral cut. -/
theorem projected (hn : 3 ≤ Fintype.card V) : Feasible (used U) := by
  refine ⟨hu.feasible,?_⟩
  intro L h b hl ho
  match L with
  | [] => simpa using empty_bound hu hn h b ho
  | [S] => simpa using single hu S (hl _ (by simp)) h b
  | [S,T] => simpa using pair_bound hu S T (hl _ (by simp)) (hl _ (by simp)) h b ho
  | S::T::A::L =>
    have hp : 0 ≤ objective (penalty (S::T::A::L) h b) (used U) :=
      objective_nonneg_of_entries hu.feasible (fun _ _ => Nat.cast_nonneg _)
    simp only [List.map_cons,List.sum_cons]
    linarith [hu.cut_slack S (hl _ (by simp)),hu.cut_slack T (hl _ (by simp)),
      hu.cut_slack A (hl _ (by simp)),slack_nonneg hu L (fun D hd => hl D (by simp [hd]))]

#print axioms projected
end
end HalfCuts
