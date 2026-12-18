import JointFee
import JoinRank
import MixedFarkas

/-!
# One distribution of connected completions

Select a completion for each state. The budget for each edge limits its mean use over all states.
The partition inequalities are necessary and sufficient.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]
    {ends : I → E → V × V} {S : I → Finset E} {p : I → ℝ} {b : E → ℝ}

open scoped Matrix

def Use (p : I → ℝ) (F : I → Finset E) (e : E) : ℝ :=
  ∑ i, if e ∈ F i then p i else 0

omit [Fintype E] in
theorem use_sum (p : I → ℝ) (F : I → Finset E) (P : Finset E) :
    (∑ e ∈ P, Use p F e) = ∑ i, p i * ((F i ∩ P).card : ℝ) := by
  unfold Use
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, nsmul_eq_mul, mul_comm]

theorem use_price (p : I → ℝ) (F : I → Finset E) (w : E → ℝ) :
    (∑ e, Use p F e * w e) = ∑ i, p i * ∑ e ∈ F i, w e := by
  simp only [Use, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]

omit [Fintype E] [Nonempty V] in
theorem partition_necessary {J : Type} [Fintype J] (hp : ∀ i, 0 ≤ p i)
    (z : J → ℝ) (F : J → I → Finset E)
    (hz : ∀ j, 0 ≤ z j) (hz1 : ∑ j, z j = 1)
    (hc : ∀ j i, Connected (ends i) (S i ∪ F j i))
    (hb : ∀ e, (∑ j, z j * Use p (F j) e) ≤ b e) :
    PartitionBounds ends S p b := by
  intro P g hg
  let R := ∑ i, p i * (((univ.image (g i)).card - 1 : ℕ) : ℝ)
  have he (j) : R ≤ ∑ e ∈ P, Use p (F j) e := by
    rw [use_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
    exact_mod_cast connected_rank_on (P := P) (hc j i) (g i) (hg i)
  calc
    R = ∑ j, z j * R := by rw [← sum_mul, hz1, one_mul]
    _ ≤ ∑ j, z j * ∑ e ∈ P, Use p (F j) e :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j) (hz j)
    _ = ∑ e ∈ P, ∑ j, z j * Use p (F j) e := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ _ := sum_le_sum fun e _ => hb e

/-- A choice below each price bound gives one mixture below all edge budgets. -/
theorem load_distribution {J : Type} [Fintype J] (L : J → E → ℝ)
    (hc : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      ∃ j, ∑ e, L j e * w e ≤ ∑ e, b e * w e) :
    ∃ z : J → ℝ, (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
      ∀ e, (∑ j, z j * L j e) ≤ b e := by
  let g : E → E → ℝ := fun e f => if f = e then 1 else 0
  let q : J → E → ℝ := fun j e => L j e - b e
  have halt (w : E → ℝ) (hw : ∀ e, 0 ≤ g e ⬝ᵥ w) : ∃ j, q j ⬝ᵥ w ≤ 0 := by
    have hw' (e) : 0 ≤ w e := by simpa [g, dotProduct, ite_mul] using hw e
    obtain ⟨j, hj⟩ := hc w hw'
    refine ⟨j, ?_⟩
    simpa only [q, dotProduct, sub_mul, sum_sub_distrib, sub_nonpos] using hj
  obtain ⟨u, z, hu, hz, hz1, he⟩ := MixedFarkas.mixed_alternative g q halt
  refine ⟨z, hz, hz1, ?_⟩
  intro e
  have hh := he e
  simp only [g, q, mul_sub, sum_sub_distrib, ← sum_mul, hz1, one_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_univ, if_true] at hh
  linarith [hu e]

theorem joint_rank_iff (hall : ∀ i, Connected (ends i) univ) (hp : ∀ i, 0 ≤ p i) :
    PartitionBounds ends S p b ↔
    ∃ (J : Type) (_ : Fintype J) (z : J → ℝ) (F : J → I → Finset E),
      (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
      (∀ j i, Connected (ends i) (S i ∪ F j i)) ∧
      ∀ e, (∑ j, z j * Use p (F j) e) ≤ b e := by
  classical
  constructor
  · intro h
    let J := {F : I → Finset E // ∀ i, Connected (ends i) (S i ∪ F i)}
    have hc (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
        ∃ j : J, ∑ e, Use p j.val e * w e ≤ ∑ e, b e * w e := by
      obtain ⟨F, hF, hle⟩ := joint_fee hall hp h w hw
      exact ⟨⟨F, hF⟩, by simpa only [use_price] using hle⟩
    obtain ⟨z, hz, hz1, he⟩ := load_distribution (fun j : J => Use p j.val) hc
    exact ⟨J, inferInstance, z, Subtype.val, hz, hz1, fun j => j.property, he⟩
  · rintro ⟨J, hJ, z, F, hz, hz1, hc, hb⟩
    exact partition_necessary hp z F hz hz1 hc hb

#print axioms joint_rank_iff

end
end RailBridge
