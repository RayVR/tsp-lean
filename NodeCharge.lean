import TerminalCell
import LineCell

/-!
# The number of nonzero remainders at a node
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {D : V → V → ℕ} {q : V → ℕ} {k : ℕ}
    {B W : Finset V} {J : Finset (Finset V)} {f : V → V → V → ℝ}

/-- Each nonzero remainder has three occurrences.
Each triple has two labels in one direction or contributes at the median. -/
theorem branch_cell (hu : TripleWeights U)
    (ha : ∀ A ∈ J, large A) (hd : ∀ A ∈ J, Disjoint A W)
    (hn : ∀ a b c, 0 ≤ f a b c)
    (he : ∀ a b c, 0 < hits W a b c → (∀ A ∈ J, hits A a b c ≤ 1) → 1 ≤ f a b c) :
    3 * (W.card : ℝ) ≤ 2 * J.card + 3 * weigh U f + 2 * ∑ A ∈ J, shoreSlack U A := by
  have h : weigh U (fun a b c => (hits W a b c : ℝ)) ≤
      weigh U ((∑ A ∈ J, sends Aᶜ) + (3:ℝ) • f) := by
    apply weigh_le hu
    intro a b c
    simp only [Pi.add_apply,sum_apply,Pi.smul_apply,smul_eq_mul]
    have hn' (A : Finset V) (_ : A ∈ J) : 0 ≤ sends Aᶜ a b c := by
      unfold sends
      split <;> norm_num
    have hz := sum_nonneg hn'
    have hp := hn a b c
    by_cases hw : hits W a b c = 0
    · rw [hw,Nat.cast_zero]
      linarith
    by_cases hj : ∀ A ∈ J, hits A a b c ≤ 1
    · have ht := he a b c (Nat.pos_of_ne_zero hw) hj
      have hm : (hits W a b c : ℝ) ≤ 3 := by exact_mod_cast hits_range W a b c
      linarith
    push_neg at hj
    obtain ⟨A,hA,hh⟩ := hj
    have ha' := hits_compl A a b c
    have hd' := hits_disjoint (hd A hA) a b c
    have ht := single_le_sum hn' hA
    rw [sends,if_pos (show hits Aᶜ a b c = 1 by omega)] at ht
    rw [show hits W a b c = 1 by omega,Nat.cast_one]
    linarith
  rw [weigh_hits hu,map_add,map_sum,map_smul,smul_eq_mul] at h
  have hsum : ∑ A ∈ J, weigh U (sends Aᶜ) ≤ ∑ A ∈ J, (2 + 2 * shoreSlack U A) := by
    apply sum_le_sum
    intro A hA
    have hp := ha A hA
    rw [weigh_two_inside hu]
    exact sub_le_self _ (shoreSlack_nonneg hu ⟨hp.2,by simpa using hp.1⟩)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hsum
  linarith

/-- A node of degree one or two needs no increase.
At a branch node, two thirds of its degree suffice. -/
theorem node_charge (hu : TripleWeights U) (hk : 0 < k)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (hz : ∀ i ∈ B, ∀ j ∈ B, D i j = 0)
    (hw : W = B.filter fun i => ¬ k ∣ q i)
    (hj : J.Nonempty)
    (ha : ∀ A ∈ J, large A) (hd : ∀ A ∈ J, Disjoint A B)
    (hp : ∀ A ∈ J, ∀ C ∈ J, A ≠ C → Disjoint A C)
    (hc : J.biUnion id = Bᶜ)
    (hm : ∀ i ∈ B, ∀ j l, (∀ A ∈ J, j ∈ A → l ∉ A) → D i j + D i l = D j l) :
    (W.card : ℝ) ≤ weigh U (medianError k q D B) + (∑ A ∈ J, shoreSlack U A) +
      if 3 ≤ J.card then 2 * (J.card : ℝ) / 3 else 0 := by
  have hW (i : V) : i ∈ W ↔ i ∈ B ∧ ¬ k ∣ q i := by rw [hw,mem_filter]
  have hw' : W ⊆ B := fun i hi => ((hW i).mp hi).1
  have hn := medianError_nonneg k q D B
  have h₁ (a b c : V) := median_one hk hs he (fun i => (hW i).mp) hm
    (a := a) (b := b) (c := c)
  by_cases h : 3 ≤ J.card
  · have hb := branch_cell hu ha (fun A hA => (hd A hA).mono_right hw') hn h₁
    have hn' : 0 ≤ ∑ A ∈ J, shoreSlack U A :=
      sum_nonneg fun A hA => shoreSlack_nonneg hu (ha _ hA)
    rw [if_pos h]
    linarith
  rw [if_neg h,add_zero]
  have hpos := card_pos.mpr hj
  by_cases h2 : J.card = 2
  · obtain ⟨A,C,hAC,rfl⟩ := card_eq_two.mp h2
    have hA : A ∈ ({A,C} : Finset (Finset V)) := by simp
    have hC : C ∈ ({A,C} : Finset (Finset V)) := by simp
    simp only [biUnion_insert,singleton_biUnion,id_eq] at hc
    rw [sum_insert (by simpa using hAC),sum_singleton]
    refine line_cell hu (ha A hA) (ha C hC) (hp A hA C hC hAC) hc hw' hn ?_ ?_
    · intro a b c hhit ha' hc'
      apply h₁ a b c hhit
      simpa using And.intro ha' hc'
    intro a b c hB hw2
    exact median_two hk hs he (fun i hi => by simp [hW i,hi]) hz hB hw2
  obtain ⟨A,rfl⟩ := card_eq_one.mp (show J.card = 1 by omega)
  simp only [singleton_biUnion,id_eq] at hc
  subst A
  have hA := ha Bᶜ (mem_singleton_self _)
  rw [sum_singleton]
  refine terminal_cell hu ⟨by simpa using hA.2,hA.1⟩
    (disjoint_sdiff_self_right) (union_sdiff_of_subset hw') hn ?_
  intro a b c hhit hw1
  apply h₁ a b c hw1
  have := hits_compl B a b c
  simpa using (show hits Bᶜ a b c ≤ 1 by omega)


#print axioms branch_cell
#print axioms node_charge
end
end HalfCuts
