import GraphResidual
import FiberValue

/-!
# Partitions with one group for each triangle

Use the complement of each label class with weight 3/4. Use the
complement of each group with weight 1/4. A triangle-free graph
can use a different group for each label.
-/

namespace GraphTours
open Finset FractionalCuts CutObjectives
noncomputable section

variable {J K V : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype V] [DecidableEq V]
variable {p : J → K} {g : J → J → Bool} {f : V → J}

theorem Groups.certificate (h : Groups g p) (hf : Function.Surjective f)
    (hp : Function.Surjective p) (hn : 3 ≤ Fintype.card K) :
    ∃ (S : J ⊕ K → Finset V) (w : J ⊕ K → ℝ),
      OrientedBound S w (fun a b => rest g p (f a) (f b))
        (fun a b => edgePrice g (f a) (f b)) ∧
      (∑ j, w j) = 3/4 * Fintype.card J + 1/4 * Fintype.card K := by
  let S : J ⊕ K → Finset V := Sum.elim
    (fun i => (univ.filter fun v => f v = i)ᶜ)
    (fun i => (univ.filter fun v => (p ∘ f) v = i)ᶜ)
  let w : J ⊕ K → ℝ := Sum.elim (fun _ => 3/4) (fun _ => 1/4)
  refine ⟨S,w,⟨?_,?_,fun a b => rest_nonneg _ _ _ _,?_,?_⟩,?_⟩
  · rintro (i|j)
    · exact large_complement (hn.trans (Fintype.card_le_of_surjective p hp)) hf i
    · exact large_complement hn (hp.comp hf) j
  · rintro (i|j) <;> norm_num [w]
  · intro a b
    rw [Fintype.sum_sum_type]
    simp only [S,w,Sum.elim_inl,Sum.elim_inr,delta_complement,← mul_sum]
    rw [fiber_delta_sum f,fiber_delta_sum (p ∘ f)]
    exact group_price g p (f a) (f b)
  · intro v a b _
    rw [Fintype.sum_sum_type]
    simp only [S,w,Sum.elim_inl,Sum.elim_inr,signTurn_complement,← mul_sum,sum_neg_distrib]
    rw [fiber_sign_sum f,fiber_sign_sum (p ∘ f)]
    exact h.perimeter (f v) (f a) (f b)
  · rw [Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,nsmul_eq_mul]
    ring

theorem price_lower [Nontrivial J] (g : J → J → Bool) (hf : Function.Surjective f)
    {x : V → V → ℝ} (hx : SubtourFeasible x) :
    (Fintype.card J : ℝ) ≤ objective (fun a b => edgePrice g (f a) (f b)) x := by
  have hmin (j : J) (_ : j ∈ univ) :
      2 ≤ cutWeight x (univ.filter fun v => f v = j) := by
    obtain ⟨a,ha⟩ := hf j
    obtain ⟨i,hi⟩ := exists_ne j
    obtain ⟨b,hb⟩ := hf i
    apply hx.subtour _ ⟨a,by simp [ha]⟩
    intro he
    have h : b ∈ univ.filter (fun v => f v = j) := by rw [he]; exact mem_univ b
    simp [hb,hi] at h
  have hs := sum_le_sum hmin
  rw [← fiber_price hx.symm f,sum_const,nsmul_eq_mul,card_univ] at hs
  refine le_trans (show (Fintype.card J : ℝ) ≤
    objective (fun u v => if f u = f v then 0 else 1) x by linarith) ?_
  unfold objective
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_right ?_ (hx.nonneg u v)
  dsimp only [edgePrice]
  split_ifs <;> norm_num

#print axioms Groups.certificate
#print axioms price_lower
end
end GraphTours
