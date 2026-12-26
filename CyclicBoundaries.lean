import ClusterOrder
import GraphBoundary
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Few cuts have small boundary in two cyclic orders

A set on a cycle is determined by its changes and one bit.
Encode two sets and a marked vertex in a slightly larger set.
A binomial estimate then pays for a union bound over the sizes.
-/

namespace RailBridge.Layers
open Finset
noncomputable section

open Equiv
variable {m k : ℕ}

private theorem twice_choose (a : ℕ) (h : 3*(a+1) ≤ m) :
    2 * m.choose a ≤ m.choose (a+1) := by
  have ht := Nat.choose_mul (show a+1 ≤ m by omega) (show a ≤ a+1 by omega)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left,Nat.choose_one_right] at ht
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a+1 by omega)
  rw [ht,mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem choose_scale (j r : ℕ) (h : 3*(j+r) ≤ m) :
    m.choose j * 2^r ≤ m.choose (j+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ 2,← Nat.add_assoc]
    exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (twice_choose _ h)

private theorem choose_tail (j : ℕ) (hk : k ≤ m/2) (hj : j ≤ k) :
    m.choose j ≤ m.choose k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ a _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- A cycle detects all nontrivial two-color cuts. -/
def CyclicOrder {I : Type} (σ : Perm I) : Prop :=
  ∀ f : I → Bool, (∀ i, f i = f (σ i)) → ∀ i j, f i = f j

private def changes (σ : Perm (Fin m)) (A : Finset (Fin m)) :=
  univ.filter fun i => decide (i ∈ A) ≠ decide (σ i ∈ A)

private theorem recover {σ : Perm (Fin m)} (hσ : CyclicOrder σ) {A B : Finset (Fin m)}
    (h : changes σ A = changes σ B) (r : Fin m) (hr : decide (r ∈ A) = decide (r ∈ B)) :
    A = B := by
  let f (i : Fin m) := decide (i ∈ A) == decide (i ∈ B)
  have hc (i) : f i = f (σ i) := by
    have hb : i ∈ changes σ A ↔ i ∈ changes σ B := by rw [h]
    simp only [changes,mem_filter,mem_univ,true_and] at hb
    unfold f
    revert hb
    generalize decide (i ∈ A) = a
    generalize decide (σ i ∈ A) = b
    generalize decide (i ∈ B) = c
    generalize decide (σ i ∈ B) = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  ext i
  simpa [f,hr] using hσ f hc i r

private def few (σ : Perm (Fin m)) (k : ℕ) :=
  (univ.powersetCard k).filter fun A => (changes σ A).card ≤ k/32

private theorem few_count {σ : Perm (Fin m)} (hσ : CyclicOrder σ)
    (hk : 1 ≤ k) (hk' : k ≤ m/2) :
    m * ((few σ k).card * (few σ k).card) ≤ m.choose k := by
  by_cases h : (few σ k).Nonempty
  · obtain ⟨A,hA⟩ := h
    obtain ⟨hA,hb⟩ := mem_filter.mp hA
    have ha := (mem_powersetCard.mp hA).2
    have hpos : 0 < k/32 := by
      by_contra! hz
      obtain ⟨r,hr⟩ := card_pos.mp (show 0 < A.card by omega)
      have he : A = univ := by
        apply recover hσ _ r (by simp [hr])
        rw [card_eq_zero.mp (show (changes σ A).card = 0 by omega)]
        simp [changes]
      rw [he,card_univ,Fintype.card_fin] at ha
      omega
    let j := 2 * (k/32) + 1
    let D := (univ : Finset (Fin m)).powersetCard j
    let R (B : Finset (Fin m)) :=
      B.powerset ×ˢ B.powerset ×ˢ B.powerset ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool)
    let r : Fin m := ⟨0,by omega⟩
    let code (x : Fin m × Finset (Fin m) × Finset (Fin m)) :=
      (({x.1} : Finset (Fin m)), changes σ x.2.1, changes σ x.2.2,
        decide (r ∈ x.2.1), decide (r ∈ x.2.2))
    have hinj : Function.Injective code := by
      rintro ⟨i,B,C⟩ ⟨i',B',C'⟩ he
      simp only [code,Prod.mk.injEq,singleton_inj] at he
      obtain ⟨rfl,hB,hC,hrB,hrC⟩ := he
      rw [recover hσ hB r hrB,recover hσ hC r hrC]
    have hmem : ∀ x ∈ univ ×ˢ few σ k ×ˢ few σ k, code x ∈ D.biUnion R := by
      rintro ⟨i,B,C⟩ hx
      simp only [mem_product,mem_univ,true_and] at hx
      have hB := (mem_filter.mp hx.1).2
      have hC := (mem_filter.mp hx.2).2
      let T := changes σ B ∪ changes σ C
      have ht := card_union_le (changes σ B) (changes σ C)
      have ht' : (insert i T).card ≤ j :=
        (card_insert_le i T).trans (by unfold j T; omega)
      obtain ⟨U,hu,hsub,he⟩ := exists_subsuperset_card_eq (subset_univ _) ht'
        (by rw [card_univ,Fintype.card_fin]; unfold j; omega)
      refine mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨hsub,he⟩,?_⟩
      simp only [code,R,mem_product,mem_powerset,mem_univ,and_true]
      exact ⟨singleton_subset_iff.mpr (hu (mem_insert_self _ _)),
        fun a ha => hu (mem_insert_of_mem (mem_union_left _ ha)),
        fun a ha => hu (mem_insert_of_mem (mem_union_right _ ha))⟩
    have hc := (card_le_card_of_injOn code hmem hinj.injOn).trans
      (card_biUnion_le_card_mul D R (2^(3*j+2)) (by
        intro B hB
        simp only [R,card_product,card_powerset,card_univ,Fintype.card_bool,
          (mem_powersetCard.mp hB).2]
        rw [show 3*j+2 = j+(j+(j+2)) by omega]
        simp only [pow_add,pow_two,le_refl]))
    simp only [card_product,card_univ,Fintype.card_fin,D,card_powersetCard] at hc
    exact hc.trans ((choose_scale _ _ (by unfold j; omega)).trans
      (choose_tail _ hk' (by unfold j; omega)))
  · simp [not_nonempty_iff_eq_empty.mp h]

private def hits (A B : Finset (Fin m)) := univ.filter fun p : Perm (Fin m) => A.image p = B

private theorem hits_le (A : Finset (Fin m)) {B C : Finset (Fin m)} (h : B.card = C.card) :
    (hits A B).card ≤ (hits A C).card := by
  let e : B ≃ C := Fintype.equivOfCardEq (by simpa using h)
  let p : Perm (Fin m) := e.extendSubtype
  have hp : B.image p = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [show p x = _ from extendSubtype_apply_of_mem e x hx]
      exact (e ⟨x,hx⟩).property
    rw [card_image_of_injective _ p.injective,h]
  apply card_le_card_of_injOn (fun q => p * q) _ (fun _ _ _ _ h => mul_left_cancel h)
  intro q hq
  have he := (mem_filter.mp hq).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change A.image (p ∘ q) = C
  rw [← image_image,he,hp]

private theorem hits_bound {A B : Finset (Fin m)} (ha : A.card = k) (hb : B.card = k) :
    m.choose k * (hits A B).card ≤ Fintype.card (Perm (Fin m)) := by
  let D := (univ : Finset (Fin m)).powersetCard k
  have he (p : Perm (Fin m)) (_ : p ∈ univ) : A.image p ∈ D :=
    mem_powersetCard.mpr ⟨subset_univ _,(card_image_of_injective _ p.injective).trans ha⟩
  have hf : ∑ C ∈ D, (hits A C).card = Fintype.card (Perm (Fin m)) := by
    simpa [hits] using sum_fiberwise_of_maps_to (g := fun p : Perm (Fin m) => A.image p)
      he (fun _ => 1 : Perm (Fin m) → ℕ)
  rw [← hf,show m.choose k = D.card by simp [D],← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ h => hits_le _ (hb.trans (mem_powersetCard.mp h).2.symm)

private def failures (σ : Perm (Fin m)) (k : ℕ) :=
  (few σ k ×ˢ few σ k).biUnion fun x => hits x.1 x.2

private theorem failure_count {σ : Perm (Fin m)} (hσ : CyclicOrder σ)
    (hk : 1 ≤ k) (hk' : k ≤ m/2) :
    m * (failures σ k).card ≤ Fintype.card (Perm (Fin m)) := by
  let D := few σ k ×ˢ few σ k
  have hi : m * D.card ≤ m.choose k := by
    rw [show D.card = _ from card_product _ _]
    exact few_count hσ hk hk'
  let n := Fintype.card (Perm (Fin m))
  have hfail : m.choose k * (failures σ k).card ≤ D.card * n := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact hits_bound (mem_powersetCard.mp (mem_filter.mp ha).1).2
      (mem_powersetCard.mp (mem_filter.mp hb).1).2
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show k ≤ m by omega))
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left m hfail).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right n hi)

private theorem good_permutation (hm : 2 ≤ m) {σ : Perm (Fin m)} (hσ : CyclicOrder σ) :
    ∃ p : Perm (Fin m), ∀ A : Finset (Fin m), A.card ≤ m/2 →
      A.card ≤ 32*((changes σ A).card + (changes σ (A.image p)).card) := by
  let S := Icc 1 (m/2)
  let n := Fintype.card (Perm (Fin m))
  have hc : (S.biUnion (failures σ)).card < n := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans_lt
    rw [mul_sum]
    have hs : S.card < m := by simp [S]; omega
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right hs (show 0 < n from Fintype.card_pos))
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun k hk => failure_count hσ (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  obtain ⟨p,hp⟩ : ∃ p : Perm (Fin m), p ∉ S.biUnion (failures σ) := by
    by_contra! hh
    have h := card_le_card (show univ ⊆ S.biUnion (failures σ) from fun i _ => hh i)
    exact (not_le_of_gt hc) (by simpa [n] using h)
  refine ⟨p,?_⟩
  intro A hA
  apply le_of_not_gt
  intro h
  apply hp
  refine mem_biUnion.mpr ⟨A.card,mem_Icc.mpr ⟨by omega,hA⟩,?_⟩
  refine mem_biUnion.mpr ⟨(A,A.image p),mem_product.mpr ⟨?_,?_⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,by dsimp; omega⟩
  · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      card_image_of_injective _ p.injective⟩,by dsimp; omega⟩

private theorem count_changes (σ : Perm (Fin m)) (f : Fin m → Bool) (b : Bool) :
    (changes σ (univ.filter fun i => f i ≠ b)).card = ∑ i, jump (f i) (f (σ i)) := by
  rw [changes,card_filter]
  apply sum_congr rfl
  intro i _
  simp only [mem_filter,mem_univ,true_and]
  cases f i <;> cases f (σ i) <;> cases b <;> decide

private theorem minority (f : Fin m → Bool) : ∃ b : Bool, (∑ i, jump (f i) b) ≤ m/2 := by
  have he : (∑ i, jump (f i) true) + (∑ i, jump (f i) false) = m := by
    rw [← sum_add_distrib]
    have h (i) : jump (f i) true + jump (f i) false = 1 := by cases f i <;> decide
    simp [h]
  by_cases h : (∑ i, jump (f i) true) ≤ m/2
  · exact ⟨true,h⟩
  · exact ⟨false,by omega⟩

/-- Two full cycles suffice for a uniform edge expansion bound. -/
theorem expanding_cycles (hm : 2 ≤ m) :
    ∃ σ τ : Perm (Fin m), CyclicOrder σ ∧ CyclicOrder τ ∧ ∀ f : Fin m → Bool,
      ∃ b : Bool, (∑ i, jump (f i) b) ≤
        32*((∑ i, jump (f i) (f (σ i))) + ∑ i, jump (f i) (f (τ i))) := by
  let σ := finRotate m
  have hσ : CyclicOrder σ := fin_rotate_constant hm
  obtain ⟨p,hp⟩ := good_permutation hm hσ
  let τ := (p.trans σ).trans p.symm
  refine ⟨σ,τ,hσ,?_,?_⟩
  · intro f hf i j
    have h (a) : (f ∘ p.symm) a = (f ∘ p.symm) (σ a) := by
      simpa [τ] using hf (p.symm a)
    simpa using hσ _ h (p i) (p j)
  intro f
  obtain ⟨b,hb⟩ := minority f
  let A := univ.filter fun i => f i ≠ b
  have he : (∑ i, jump (f i) b) = A.card := by simp [jump,A,card_filter,ite_not]
  have hpA : A.image p = univ.filter fun i => (f ∘ p.symm) i ≠ b := by
    ext i
    simp [A,← Equiv.eq_symm_apply]
  have h := hp A (he ▸ hb)
  rw [hpA,count_changes,count_changes,← Equiv.sum_comp p
    (fun i => jump ((f ∘ p.symm) i) ((f ∘ p.symm) (σ i)))] at h
  refine ⟨b,?_⟩
  rw [he]
  simpa [τ] using h

#print axioms expanding_cycles

end
end RailBridge.Layers
