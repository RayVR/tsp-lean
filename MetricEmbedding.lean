import StarInsertion
import SubtourSubset
import SupportClosure

/-!
# Metric embeddings that preserve the cost of a unique optimum

An injection can increase old distances. If the enlarged point has
no additional cost, the distances on the old support stay exact.
At denominator two every added city must also pass the star test.
-/

namespace FractionalCuts
open Finset PairMeanCost
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {W : Type} [Fintype W] [DecidableEq W]

private theorem project_injection (hn : 2 ≤ Fintype.card V)
    {e : V → W} (he : Function.Injective e)
    {y : W → W → ℝ} (hy : SubtourFeasible y) :
    ∃ z : V → V → ℝ, SubtourFeasible z ∧ (∀ i j, y (e i) (e j) ≤ z i j) ∧
      (∀ d, NatScaled d y → NatScaled d z) ∧
      ∀ D : W → W → ℝ, (∀ i j, D i j = D j i) →
        (∀ i j k, D i k ≤ D i j + D j k) →
        objective (fun i j => D (e i) (e j)) z ≤ objective D y := by
  let S := univ.image e
  have hS : 2 ≤ S.card := by simpa [S,card_image_of_injective _ he] using hn
  let f : V → S := fun i => ⟨e i,mem_image_of_mem e (mem_univ i)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => he (congrArg Subtype.val hij),?_⟩
    rintro ⟨w,hw⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp hw
    exact ⟨i,Subtype.ext hi⟩
  let E := Equiv.ofBijective f hf
  obtain ⟨z,hz,hlo,hd,hc⟩ := subtour_on_subset hy S hS
  refine ⟨fun i j => z (E i) (E j),HalfCuts.subtourFeasible_relabel E hz,
    fun i j => hlo (E i) (E j),fun d h i j => hd d h (E i) (E j),?_⟩
  intro D hs ht
  exact le_trans (HalfCuts.objective_relabel E (fun i j : S => D i j) z).le (hc D hs ht)

variable {d : ℕ} {c x : V → V → ℝ} {D y : W → W → ℝ} {e : V → W}

variable (hn : 2 ≤ Fintype.card V)
variable (he : Function.Injective e)
variable (hD : ∀ i j, D i j = D j i) (hT : ∀ i j k, D i k ≤ D i j + D j k)
variable (hc : ∀ i j, c i j ≤ D (e i) (e j))
variable (hy : SubtourFeasible y) (hdy : NatScaled d y)
variable (hcost : objective D y ≤ objective c x)
variable (hmin : ∀ z, SubtourFeasible z → NatScaled d z → objective c z ≤ objective c x → z = x)

include hn he hD hT hc hy hdy hcost hmin in
/-- Noncontraction and absence of a cost increase force an isometry on
the old support. The enlarged table can only decrease the old weights. -/
theorem support_isometry :
    (∀ i j, y (e i) (e j) ≤ x i j) ∧
    (∀ i j, 0 < x i j → D (e i) (e j) = c i j) := by
  obtain ⟨z,hz,hlo,hd,hu⟩ := project_injection hn he hy
  have hu' := (hu D hD hT).trans hcost
  have hzx := hmin z hz (hd d hdy) ((HalfCuts.objective_mono hz hc).trans hu')
  subst z
  refine ⟨hlo,?_⟩
  intro i j hij
  by_contra h
  have hlt : c i j < D (e i) (e j) := lt_of_le_of_ne (hc i j) (Ne.symm h)
  have hstrict : (∑ a, ∑ b, c a b * x a b) < ∑ a, ∑ b, D (e a) (e b) * x a b := by
    have hle (a b) := mul_le_mul_of_nonneg_right (hc a b) (hz.nonneg a b)
    apply sum_lt_sum (fun a _ => sum_le_sum (fun b _ => hle a b))
    exact ⟨i,mem_univ _,sum_lt_sum (fun b _ => hle i b)
      ⟨j,mem_univ _,mul_lt_mul_of_pos_right hlt hij⟩⟩
  exact not_lt_of_ge hu' (mul_lt_mul_of_pos_left hstrict (by norm_num : (0 : ℝ) < 1/2))

include hn he hD hT hc hy hdy hcost hmin in
/-- All added cities meet the star condition at the same half-integral
optimum. There is no restriction on the edges between added cities. -/
theorem embedding_star (hs : ∀ i j, c i j = c j i)
    (hx : SubtourFeasible x) (hdx : NatScaled d x) (hd : 0 < d) (hu : d ≤ 2)
    (s : W) (hnew : ∀ i, s ≠ e i) :
    ∃ a, 1 ≤ ∑ i, if c a i = D s (e a) + D s (e i) then x a i else 0 := by
  let f : Option V → W := fun i => i.elim s e
  have hf : Function.Injective f := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (hnew j h).elim
    · exact (hnew i h.symm).elim
    · exact congrArg some (he h)
  have hn' : 2 ≤ Fintype.card (Option V) := by rw [Fintype.card_option]; omega
  obtain ⟨z,hz,_,hdz,hp⟩ := project_injection hn' hf hy
  let C : Option V → Option V → ℝ := fun i j =>
    match i,j with
    | some a,some b => c a b
    | _,_ => D (f i) (f j)
  have hs' (i j : Option V) : C i j = C j i := by
    cases i <;> cases j <;> first | rfl | exact hs _ _ | exact hD _ _
  have hle (i j : Option V) : C i j ≤ D (f i) (f j) := by
    cases i <;> cases j <;> first | exact le_rfl | exact hc _ _
  have ht' (i j : V) : C (some i) (some j) ≤ C none (some i) + C none (some j) := by
    change c i j ≤ D s (e i) + D s (e j)
    rw [hD s (e i)]
    exact (hc i j).trans (hT _ _ _)
  exact (star_insertion_iff hn C hs' ht' hx hdx hmin hd hu).mp
    ⟨z,hz,hdz d hdy,(HalfCuts.objective_mono hz hle).trans ((hp D hD hT).trans hcost)⟩

#print axioms support_isometry
#print axioms embedding_star

end
end FractionalCuts
