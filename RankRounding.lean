import RankDirection
import PartitionDirection
import RankClasses

/-!
# Integral rounding with group sums and supermodular constraints

At an extreme point, suppose that some coordinates are fractional.
The groups give one partition. The tight rank constraints give the second.
Each part has integer mass. A part with one fractional coordinate must contain a second one.
A nonzero direction with zero sums on the two partitions then contradicts extremality.
-/

namespace RailBridge
open Finset

variable {E J : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
    {r : Finset E → ℕ} {g : E → J} {m : J → ℕ} {x : E → ℝ}

theorem rank_integral (hr : ∀ P Q, r P + r Q ≤ r (P ∪ Q) + r (P ∩ Q))
    (hx : x ∈ Set.extremePoints ℝ (rankSection r g m)) (i : E) :
    x i = 0 ∨ x i = 1 := by
  classical
  by_contra h
  let U := univ.filter fun e => x e ≠ 0 ∧ x e ≠ 1
  have hu (e) : e ∈ U ↔ x e ≠ 0 ∧ x e ≠ 1 := by simp [U]
  obtain ⟨f, hf, ht⟩ := rank_classes hr hx.1
  have hp {A : Type} [DecidableEq A] (a : E → A)
      (ha : ∀ j, ∃ z : ℤ, (∑ i ∈ univ.filter (fun i => a i = j), x i) = (z : ℝ))
      (e : E) (he : e ∈ U) : ∃ j ∈ U, j ≠ e ∧ a j = a e := by
    simp_rw [hu]
    exact another_fraction hx.1.1 a ha e ((hu e).mp he)
  have hg (j) : ∃ z : ℤ, (∑ i ∈ univ.filter (fun i => g i = j), x i) = (z : ℝ) :=
    ⟨m j, by rw [Int.cast_natCast, hx.1.2.1]⟩
  obtain ⟨d, hd, hU, hf₀, hg₀⟩ := partition_direction f g U
    ⟨i, (hu i).mpr (not_or.mp h)⟩ (hp f hf) (hp g hg)
  apply hd
  refine rank_direction_zero hx d (fun e he => hU e (fun h' => (not_or.mpr ((hu e).mp h')) he)) hg₀ ?_
  intro P hP
  rw [← sum_fiberwise_of_maps_to (s := P) (t := P.image f) (g := f)
    (fun e he => mem_image_of_mem _ he) d]
  refine sum_eq_zero fun a ha => ?_
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  have heq : P.filter (fun y => f y = f e) = univ.filter (fun y => f y = f e) := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hy => ⟨ht P hP e he y hy,hy⟩⟩
  rw [heq]
  exact hf₀ _

theorem rank_round (hr : ∀ P Q, r P + r Q ≤ r (P ∪ Q) + r (P ∩ Q))
    (hx : x ∈ rankSection r g m) (w : E → ℝ) :
    ∃ F : Finset E,
      (∀ j, (F.filter fun e => g e = j).card = m j) ∧
      (∀ P, (r P : ℝ) ≤ ∑ e ∈ P, if e ∈ F then (1 : ℝ) else 0) ∧
      (∑ e ∈ F, w e) ≤ ∑ e, x e * w e := by
  classical
  obtain ⟨y,hy,hw⟩ := extreme_rank_min r g m w x hx
  let F := univ.filter fun i => y i = 1
  have hval (i) : y i = if i ∈ F then 1 else 0 := by
    rcases rank_integral hr hy i with h | h <;> simp [F,h]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro j
    have h := hy.1.2.1 j
    rw [sum_congr rfl (fun i _ => hval i), ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
    rw [show ({i | g i = j} : Finset E).filter (fun i => i ∈ F) =
        F.filter (fun e => g e = j) by ext; simp [and_comm]] at h
    exact_mod_cast h
  · intro P
    exact (hy.1.2.2 P).trans_eq (sum_congr rfl fun i _ => hval i)
  · simpa only [hval, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] using hw

#print axioms rank_integral
#print axioms rank_round

end RailBridge
