import GirthTours.Expansion
import CubicLinks.Price

/-!
# The common repair cost at degree 2d

Give each factor L copies. Each edge can pay the other d-1
factors. A cut of size 2L(d-1) gives a reserve of L(d-1)
edges for each factor.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

open PairRank

variable {X : Fin d → Finset E}
    (hu : ∀ e, ∃! i, e ∈ X i)
    (hX : ∀ i, Two g (X i))

include hu in
omit [Fintype E] in
theorem covered (e : E) : (∑ i, if e ∈ X i then 1 else 0 : ℕ) = 1 := by
  obtain ⟨j,hj,ht⟩ := hu e
  have h (i) : e ∈ X i ↔ i = j := ⟨ht i,by rintro rfl; exact hj⟩
  simp [h]

include hu in
omit [Fintype E] in
theorem missing (hd : 2 ≤ d) (P : Finset E) :
    (∑ i, (P \ X i).card) = (d-1) * P.card := by
  have h : ∑ i, (P ∩ X i).card = P.card := by
    simp_rw [← filter_mem_eq_inter,card_filter]
    rw [sum_comm]
    simp_rw [covered hu]
    simp
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => card_sdiff_add_card_inter P (X i))
  rw [sum_add_distrib,h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  have ht : (d-1) * P.card + P.card = d * P.card := by
    rw [← Nat.succ_mul,show (d-1).succ = d by omega]
  omega

variable [Nonempty V] (hall : Connected g univ)
    (hw : Join.FactorWidth g (2 * L * (d - 1)))

include hX hall hw in
theorem allowance (i : Fin d) (P Z : Finset E) (hz : (Z \ X i).card ≤ L * (d - 1)) :
    L * (d - 1) * repairRank g (X i) P ≤ ((P \ Z) \ X i).card := by
  rw [show (P \ Z) \ X i = (X i)ᶜ ∩ (P \ Z) by ext; simp; tauto]
  refine CubicLinks.price_of_width (D := ∅) hall ?_ ?_ P
  · intro f hn hf
    have hs : changes g f ⊆ (X i)ᶜ := fun e he =>
      mem_compl.mpr fun h => (mem_filter.mp he).2 (hf e h)
    rw [inter_eq_right.mpr hs,← mul_assoc]
    exact (hw (X i) (hX i) f hn hf).trans (Nat.le_add_right _ _)
  · rwa [card_empty,add_zero,show (X i)ᶜ ∩ Z = Z \ X i by ext; simp; tauto]

include hu hX hall hw in
theorem protected_rank (hd : 2 ≤ d) (Z : Finset E)
    (hz : ∀ i, (Z \ X i).card ≤ L * (d - 1)) (P : Finset E) :
    L * (∑ i, repairRank g (X i) P) ≤ (P \ Z).card := by
  have hs := sum_le_sum (s := univ) fun i _ => allowance hX hall hw i P Z (hz i)
  rw [← mul_sum,missing hu hd,mul_comm L,mul_assoc] at hs
  exact Nat.le_of_mul_le_mul_left hs (by omega)

#print axioms protected_rank

include hX in
omit [Nonempty V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem size (i : Fin d) : (X i).card = Fintype.card V := by
  have h := hX i (fun _ => 1)
  simp only [sum_const,smul_eq_mul,card_univ] at h
  omega

include hu hX in
omit [Nonempty V] [DecidableEq V] in
private theorem size_missing (i : Fin d) (P : Finset E) :
    (P \ X i).card ≤ (d-1) * Fintype.card V := by
  refine (card_le_card (sdiff_subset_sdiff (subset_univ P) Subset.rfl)).trans ?_
  have ht := copies_sum X univ
  have he : Fintype.card E = d * Fintype.card V := by
    simp only [copies,covered hu,sum_const,smul_eq_mul,card_univ,inter_univ,
      size hX,Fintype.card_fin,mul_one] at ht
    exact ht
  have hh := card_sdiff_add_card_inter univ (X i)
  rw [univ_inter,card_univ,he,size hX] at hh
  rw [Nat.sub_mul,one_mul]
  omega

include hu hX hall hw in
theorem uniform_rank (hd : 2 ≤ d) (P : Finset E) :
    Fintype.card V * L * (∑ i, repairRank g (X i) P) ≤
      (Fintype.card V - L) * P.card := by
  let n := Fintype.card V
  let t := L * (d - 1)
  have h (i : Fin d) : n * (t * repairRank g (X i) P) ≤ (n - L) * (P \ X i).card := by
    obtain ⟨Z,hz,he⟩ := exists_subset_card_eq (min_le_right t (P \ X i).card)
    have hm : (Z \ X i).card ≤ t := (card_le_card sdiff_subset).trans
      (he.le.trans (min_le_left _ _))
    have hs := allowance hX hall hw i P Z hm
    rw [show (P \ Z) \ X i = (P \ X i) \ Z by ext; simp; tauto] at hs
    have hu' := card_sdiff_add_card_inter (P \ X i) Z
    rw [inter_eq_right.mpr hz,he] at hu'
    change t * _ ≤ _ at hs
    by_cases hc : (P \ X i).card ≤ t
    · rw [show t * repairRank g (X i) P = 0 by omega,mul_zero]
      exact Nat.zero_le _
    have hv : t * repairRank g (X i) P + t ≤ (P \ X i).card := by omega
    have hb := Nat.mul_le_mul_left n hv
    have ha := Nat.mul_le_mul_left L (size_missing hu hX i P)
    change L * _ ≤ L * ((d-1) * n) at ha
    rw [← mul_assoc,mul_comm _ n] at ha
    change L * _ ≤ n * t at ha
    rw [mul_add] at hb
    rw [Nat.sub_mul]
    omega
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [← mul_sum,← mul_sum,← mul_sum,missing hu hd] at hs
  apply Nat.le_of_mul_le_mul_left (c := d-1) _ (by omega)
  change (d-1) * (n * L * _) ≤ (d-1) * ((n-L) * P.card)
  unfold t at hs
  convert hs using 1 <;> ring

#print axioms uniform_rank

end
end RailBridge.GirthTours
