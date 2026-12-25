import Mathlib.Combinatorics.Hall.Basic
import EvenLoads

/-!
# Omission requests on a cycle

Each row prescribes the edges with even multiplicity. A row can omit one
such edge. Hall's condition gives the exact test for unequal edge budgets.
-/

namespace RailBridge.Join

open Finset

variable {V J : Type} [DecidableEq V] [Fintype J] [DecidableEq J]

private theorem assign_omissions (D : J → Finset V) (k : V → ℕ)
    (h : ∀ S : Finset V,
      ∑ i ∈ S, k i ≤ (univ.filter fun j => ∃ i ∈ S, i ∈ D j).card) :
    ∃ P : V → Finset J, (∀ i, (P i).card = k i) ∧
      (∀ i j, j ∈ P i → i ∈ D j) ∧ ∀ i q j, j ∈ P i → j ∈ P q → i = q := by
  let R (p : Σ i, Fin (k i)) (j : J) := p.1 ∈ D j
  have hall (A : Finset (Σ i, Fin (k i))) :
      A.card ≤ (univ.filter fun j => ∃ p ∈ A, R p j).card := by
    let S := A.image Sigma.fst
    calc
      _ ≤ (S.sigma fun i => (univ : Finset (Fin (k i)))).card :=
        card_le_card fun p hp => mem_sigma.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
      _ = ∑ i ∈ S, k i := by simp [card_sigma]
      _ ≤ _ := (h S).trans (card_le_card (by
        intro j hj
        obtain ⟨hj,i,hi,hij⟩ := mem_filter.mp hj
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        exact mem_filter.mpr ⟨hj,p,hp,hij⟩))
  obtain ⟨a,ha,had⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  refine ⟨fun i => univ.image (fun l : Fin (k i) => a ⟨i,l⟩),fun i => ?_,?_,?_⟩
  · rw [card_image_of_injective _ (by
      intro x y hxy
      have he : (⟨i,x⟩ : Σ i, Fin (k i)) = ⟨i,y⟩ := ha hxy
      simpa using he),card_univ,Fintype.card_fin]
  · intro i j hji
    obtain ⟨x,_,rfl⟩ := mem_image.mp hji
    exact had ⟨i,x⟩
  · intro i q j hji hjq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hji
    obtain ⟨y,_,hy⟩ := mem_image.mp hjq
    exact congrArg Sigma.fst (ha hy.symm)

/-- The load at an edge outside D is odd. Each row can omit at most one edge. -/
theorem cycle_omissions_iff (D : J → Finset V) (b : V → ℕ) :
    (∃ x : J → V → ℕ,
      (∀ j i, Even (x j i) ↔ i ∈ D j) ∧
      (∀ j i q, x j i = 0 → x j q = 0 → i = q) ∧
      ∀ i, ∑ j, x j i ≤ b i) ↔
    ∀ S : Finset V, (∑ i ∈ S,
        (Fintype.card J + (univ.filter fun j => i ∈ D j).card - b i + 1) / 2) ≤
      (univ.filter fun j => ∃ i ∈ S, i ∈ D j).card := by
  constructor
  · rintro ⟨x,hx,ho,hb⟩ S
    calc
      _ ≤ ∑ i ∈ S, ∑ j, if x j i = 0 then 1 else (0 : ℕ) := by
        apply sum_le_sum
        intro i _
        have hs := sum_le_sum (s := univ) (fun j _ => show
            1 + (if i ∈ D j then 1 else 0) ≤ x j i + 2 * (if x j i = 0 then 1 else 0) by
          have hp := (hx j i).symm.trans Nat.even_iff
          by_cases hz : x j i = 0
          · rw [if_pos hz]
            split <;> omega
          rw [if_neg hz]
          by_cases hd : i ∈ D j
          · rw [if_pos hd]
            have := hp.mp hd
            omega
          rw [if_neg hd]
          omega)
        rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter] at hs
        simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hs
        have := hb i
        omega
      _ ≤ _ := by
        rw [sum_comm,card_filter]
        refine sum_le_sum fun j _ => ?_
        rw [← card_filter]
        split
        · apply card_le_one.mpr
          intro i hi q hq
          exact ho j i q (mem_filter.mp hi).2 (mem_filter.mp hq).2
        · rename_i h
          refine le_of_eq (card_eq_zero.mpr (eq_empty_iff_forall_not_mem.mpr ?_))
          intro i hi
          obtain ⟨hi,hz⟩ := mem_filter.mp hi
          exact h ⟨i,hi,(hx j i).mp (hz.symm ▸ Even.zero)⟩
  intro h
  let k := fun i => (Fintype.card J + (univ.filter fun j => i ∈ D j).card - b i + 1) / 2
  obtain ⟨P,hp,hd,ho⟩ := assign_omissions D k h
  let x (j : J) (i : V) : ℕ := if j ∈ P i then 0 else if i ∈ D j then 2 else 1
  refine ⟨x,fun j i => ?_,fun j i q hi hq => ?_,fun i => ?_⟩
  · by_cases hj : j ∈ P i
    · simp [x,hj,hd i j hj]
    by_cases he : i ∈ D j <;> simp [x,hj,he]
  · have hz (v : V) (h : x j v = 0) : j ∈ P v := by
      by_cases hn : j ∈ P v
      · exact hn
      by_cases hd : v ∈ D j <;> simp [x,hn,hd] at h
    exact ho i q j (hz _ hi) (hz _ hq)
  · have he j : x j i + 2 * (if j ∈ P i then 1 else 0) =
        1 + (if i ∈ D j then 1 else 0) := by
      by_cases hj : j ∈ P i
      · simp [x,hj,hd i j hj]
      by_cases hi : i ∈ D j <;> simp [x,hj,hi]
    have hs := sum_congr (s₁ := univ) rfl fun j _ => he j
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,← card_filter,← card_filter] at hs
    simp only [sum_const,card_univ,smul_eq_mul,mul_one,filter_mem_eq_inter,
      univ_inter,hp,k] at hs
    omega

#print axioms cycle_omissions_iff


/-- Half the occurrences can be omitted if each edge occurs an even number of times.
One row can have three positions. All other rows have at most two. -/
theorem small_omissions (D : J → Finset V)
    (he : ∀ i, Even (univ.filter fun j => i ∈ D j).card)
    (T : Finset J) (ht : T.card ≤ 1)
    (hs : ∀ j, (D j).card ≤ 2 + if j ∈ T then 1 else 0) :
    ∃ x : J → V → ℕ,
      (∀ j i, Even (x j i) ↔ i ∈ D j) ∧
      (∀ j i q, x j i = 0 → x j q = 0 → i = q) ∧
      ∀ i, ∑ j, x j i ≤ Fintype.card J := by
  apply (cycle_omissions_iff D (fun _ => Fintype.card J)).mpr
  intro S
  let U := univ.filter fun j => ∃ i ∈ S, i ∈ D j
  have count : ∑ i ∈ S, (univ.filter fun j => i ∈ D j).card =
      ∑ j ∈ U, (S ∩ D j).card := by
    simp only [card_filter]
    rw [sum_comm]
    symm
    calc
      _ = ∑ j ∈ U, ∑ i ∈ S, if i ∈ D j then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro j _
        rw [← card_filter,filter_mem_eq_inter]
      _ = _ := sum_subset (filter_subset _ _) (by
        intro j hj hn
        apply sum_eq_zero
        intro i hi
        exact if_neg fun he => hn (mem_filter.mpr ⟨hj,i,hi,he⟩))
  have hsum : ∑ j ∈ U, (S ∩ D j).card ≤ 2 * U.card + 1 := by
    calc
      _ ≤ ∑ j ∈ U, (2 + if j ∈ T then 1 else (0 : ℕ)) :=
        sum_le_sum fun j _ => (card_le_card inter_subset_right).trans (hs j)
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← card_filter,filter_mem_eq_inter]
        exact Nat.add_le_add_left ((card_le_card inter_subset_right).trans ht) _
  have heq : 2 * (∑ i ∈ S,
      (Fintype.card J + (univ.filter fun j => i ∈ D j).card - Fintype.card J + 1) / 2) =
      ∑ j ∈ U, (S ∩ D j).card := by
    rw [← count,mul_sum]
    apply sum_congr rfl
    intro i _
    obtain ⟨a,ha⟩ := he i
    omega
  change _ ≤ U.card
  omega

#print axioms small_omissions

end RailBridge.Join
