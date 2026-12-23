import ManyPairs.ClassTours
import Mathlib.Combinatorics.Hall.Finite

/-!
# Distinct neighbors after contraction
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r v : V} {F U A : Finset V} {D : Finset E}

open FractionalCuts PairMeanCost TSPRealTours

variable [Fintype V] {Q : Type} [Fintype Q] [DecidableEq Q] {x : V → V → ℝ}

omit [Fintype Q] in
private theorem neighbors_for_demands (A : Finset Q) (d : Q → ℕ) (N : Q → Finset Q)
    (h : ∀ B ⊆ A, ∑ i ∈ B, d i ≤ (B.biUnion N).card) :
    ∃ M : Q → Finset Q, (∀ i ∈ A, M i ⊆ N i ∧ (M i).card = d i) ∧
      (∀ j, (A.filter fun i => j ∈ M i).card ≤ 1) := by
  let R (i : Q) := ({i} : Finset Q) ×ˢ range (d i)
  let U := A.biUnion R
  let f (u : ↥U) := u.val.1
  have hmem (u : ↥U) : f u ∈ A ∧ u.val ∈ R (f u) := by
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp u.property
    have he : f u = i := mem_singleton.mp (mem_product.mp hu).1
    rw [he]
    exact ⟨hi,hu⟩
  have hall (B : Finset ↥U) : B.card ≤ (B.biUnion fun u => N (f u)).card := by
    have hsub : B.image f ⊆ A := by
      intro i hi
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      exact (hmem u).1
    have hu : B.image Subtype.val ⊆ (B.image f).biUnion R := by
      intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨f u,mem_image_of_mem f hu,(hmem u).2⟩
    have hcard := (card_le_card hu).trans card_biUnion_le
    rw [card_image_of_injective _ Subtype.val_injective] at hcard
    simp only [R,card_product,card_singleton,one_mul,card_range] at hcard
    apply (hcard.trans (h _ hsub)).trans
    apply card_le_card
    intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨u,hu,hv⟩
  obtain ⟨z,hz,hN⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' (fun u => N (f u))).mp hall
  let M (i : Q) := (univ.filter fun u => f u = i).image z
  refine ⟨M,?_,?_⟩
  · intro i hi
    constructor
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      rw [← (mem_filter.mp hu).2]
      exact hN u
    dsimp only [M]
    rw [card_image_of_injective _ hz]
    have eq : (univ.filter fun u => f u = i).image Subtype.val = R i := by
      ext u
      constructor
      · intro hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        rw [← (mem_filter.mp hv).2]
        exact (hmem v).2
      intro hu
      have hU : u ∈ U := mem_biUnion.mpr ⟨i,hi,hu⟩
      exact mem_image.mpr ⟨⟨u,hU⟩,mem_filter.mpr ⟨mem_univ _,mem_singleton.mp
        (mem_product.mp hu).1⟩,rfl⟩
    rw [← card_image_of_injective _ Subtype.val_injective, eq]
    simp [R]
  intro j
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨a,ha,he⟩ := mem_image.mp (mem_filter.mp hu).2
  obtain ⟨b,hb,hf⟩ := mem_image.mp (mem_filter.mp hv).2
  exact (mem_filter.mp ha).2.symm.trans
    ((congrArg f (hz (he.trans hf.symm))).trans (mem_filter.mp hb).2)

/-- The degree in the quotient is the cut weight of a class.
The number of distinct neighbors must pay this degree plus two per selected class. -/
theorem class_limits (hx : SubtourFeasible x) (hh : NatScaled 2 x)
    (pi : V → Q) (A : Finset Q)
    (hall : ∀ B ⊆ A, (∑ v ∈ B, (degree (contract pi x) v + 2)) ≤
      ((B.biUnion fun v => univ.filter fun i => 0 < contract pi x v i).card : ℝ)) :
    ∃ m : Q → Q → ℕ, (∀ v ∈ A, (∑ i, max (2 * contract pi x v i - m v i) 0) + 2 ≤
      degree (contract pi x) v) ∧ ∀ i, (∑ u ∈ A, m u i) ≤ 1 := by
  let w := contract pi x
  have heven := evenScaledCuts_of_feasible hx hh
  have hscaled := natScaled_contract pi hh
  have hnn := contract_nonneg pi hx.nonneg
  have hcount (v : Q) : ∃ k : ℕ, degree w v = k := by
    unfold w degree
    rw [cutWeight_contract]
    obtain ⟨k,⟨l,he⟩,h⟩ := heven (univ.filter fun u => pi u ∈ ({v} : Finset Q))
    rw [he] at h
    push_cast at h
    exact ⟨l,by linarith only [h]⟩
  choose d hd using hcount
  let N (v : Q) := univ.filter fun i => 0 < w v i
  have hexpand (B) (hB : B ⊆ A) : ∑ v ∈ B, (d v + 2) ≤ (B.biUnion N).card := by
    have h : (∑ v ∈ B, (degree w v + 2)) ≤ ((B.biUnion N).card : ℝ) := hall B hB
    simp_rw [hd] at h
    exact_mod_cast h
  obtain ⟨M,hm,hunique⟩ := neighbors_for_demands A (fun v => d v + 2) N hexpand
  let m (v i : Q) : ℕ := if i ∈ M v then 1 else 0
  refine ⟨m,?_,?_⟩
  · intro v hv
    have hle (i : Q) : (m v i : ℝ) ≤ 2 * w v i := by
      by_cases hi : i ∈ M v
      · have hp : 0 < w v i := (mem_filter.mp ((hm v hv).1 hi)).2
        obtain ⟨k,hk⟩ := hscaled v i
        have hk' : 2 * w v i = k := by simpa [w] using hk
        have hkpos : (0 : ℝ) < k := by linarith
        have hkN : 0 < k := by exact_mod_cast hkpos
        rw [hk',show m v i = 1 by simp [m,hi]]
        exact_mod_cast (Nat.succ_le_iff.mpr hkN)
      simp only [m,if_neg hi,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (hnn v i)
    have hsum : ∑ i, w v i = degree w v := by
      simp only [degree, cutWeight, crossWeight, sum_singleton]
      rw [← add_sum_erase univ (fun i => w v i) (mem_univ v),show w v v = 0 from contract_diag pi x v,
        zero_add]
      congr 1
      ext i
      simp [eq_comm]
    have hchosen : ∑ i, (m v i : ℝ) = degree w v + 2 := by
      simp only [m,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,← sum_filter,filter_mem_eq_inter,
        univ_inter,sum_const,nsmul_eq_mul,mul_one,(hm v hv).2,hd,Nat.cast_add,Nat.cast_ofNat]
    change (∑ i, max (2 * w v i - (m v i : ℝ)) 0) + 2 ≤ degree w v
    simp_rw [fun i => max_eq_left (sub_nonneg.mpr (hle i)),sum_sub_distrib,← mul_sum,hsum,hchosen]
    linarith
  intro i
  simpa only [m,← sum_filter,sum_const,smul_eq_mul,mul_one] using hunique i

#print axioms class_limits

/-- A Hall inequality on distinct neighbors gives the four-thirds bound for one list
of tours. A class with more than one city has price zero. -/
theorem class_hall_tours [Nontrivial Q] (hx : SubtourFeasible x) (hh : NatScaled 2 x)
    {pi : V → Q} (hpi : Function.Surjective pi) (A : Finset Q)
    (hsep : ∀ v, 2 < degree (contract pi x) v → ∀ u ∈ A, contract pi x v u = 0)
    (hall : ∀ B ⊆ A, (∑ v ∈ B, (degree (contract pi x) v + 2)) ≤
      ((B.biUnion fun v => univ.filter fun i => 0 < contract pi x v i).card : ℝ)) (o : V) :
    ∃ q : ℕ, 0 < q ∧ ∃ l : Fin (3*q) → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) → (∀ i j, pi i = pi j → c i j = 0) →
      ∀ (b : ℝ) (p : Q → ℝ), 0 ≤ b → (∀ u, 0 ≤ p u) → (∀ u, p u ≤ b) →
      (∀ u ∉ A, p u = b) → (∀ i j, pi i = pi j → i ≠ j → p (pi i) = 0) →
      (∀ i j, 0 < x i j → c i j = p (pi i) + p (pi j)) →
      (∑ i, pathCost c o (l i) o) ≤ (q : ℝ) * (4 * objective c x - 4*b) := by
  obtain ⟨m,hm,hu⟩ := class_limits hx hh pi A hall
  obtain ⟨q,hq,l,hl,h⟩ := class_star_tours hx hh hpi A m hsep hm hu o
  refine ⟨q,hq,l,hl,?_⟩
  intro c cs cz ct hz b p hb hp hub hout hsingle hc
  rw [objective_on_support hx (fun i => p (pi i)) hc,
    sum_comp_eq_sum_of_singleton_positive pi hpi p hsingle,
    ← mul_assoc, show (4 : ℝ) * 2 = 8 by norm_num]
  exact h c cs cz ct hz b p hb hp hub hout hsingle (fun i j hij => (hc i j hij).le)

#print axioms class_hall_tours

end
end RailBridge.Paired
