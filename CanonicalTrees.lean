import SingletonShift
import ShiftPrice

/-!
# A reduced range for the multiplicities of large splits

Replace k copies of a large split by k copies of its singleton leaves.
The subtour bound on the large set pays for this change.
-/

namespace HalfCuts
open Finset FractionalCuts

theorem canonical_subtrees_gap {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    {k : ℕ} (hk : 0 < k) (r : V) :
    ∀ (M : Multiset (Finset V)),
      (∀ S ∈ M, S.Nonempty ∧ r ∉ S) →
      (∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
      (∀ a b, Even (lengthSum M a b)) →
      ∃ K : Multiset (Finset V),
        (∀ S ∈ K, S.Nonempty ∧ r ∉ S) ∧
        (∀ A ∈ K, ∀ B ∈ K, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
        (∀ a b, Even (lengthSum K a b)) ∧
        (∀ S, K.count S < 2 * k) ∧
        (∀ S, large S → K.count S < k) ∧
        ((((K.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice K k) x) →
          ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x) ∧
        k * (K.card ⌈/⌉ k) - K.card = k * (M.card ⌈/⌉ k) - M.card := by
  classical
  intro M hm hc he
  generalize hd : (M.filter large).card = n
  induction n using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases ht : ∀ S, large S → M.count S < k
    · obtain ⟨K, hKM, hmK, hcK, heK, hredK, himp, hgap⟩ :=
        reduced_subtrees_gap hx hk r M hm hc he
      exact ⟨K, hmK, hcK, heK, hredK,
        fun S hs => lt_of_le_of_lt (Multiset.count_le_of_le S hKM) (ht S hs),
        himp, hgap⟩
    push_neg at ht
    obtain ⟨S,hs,hnS⟩ := ht
    let R := Multiset.replicate k S
    let K := M - R
    let P := singletonCopies k S
    have hR : R ≤ M := Multiset.le_count_iff_replicate_le.mp hnS
    have hsum : K + R = M := Multiset.sub_add_cancel hR
    have hK : K ≤ M := hsum ▸ (Multiset.le_add_right K R)
    have hS := hm S (Multiset.count_pos.mp (lt_of_lt_of_le hk hnS))
    obtain ⟨hm',hc',hf,hp,hl⟩ := singleton_shift r S hS.2 K
      (fun T hT => hm T (Multiset.mem_of_le hK hT))
      (fun A hA B hB => hc A (Multiset.mem_of_le hK hA) B (Multiset.mem_of_le hK hB)) k
    have hcard : (K + P).card = M.card + k * (S.card - 1) := by
      have hpos : 1 ≤ S.card := card_pos.mpr hS.1
      rw [← hsum,Multiset.card_add,Multiset.card_add,hp,show R.card = k by simp [R]]
      rw [Nat.mul_sub, Nat.mul_one]
      have := Nat.le_mul_of_pos_right k hpos
      omega
    have hlen (a b : V) (hab : a ≠ b) :
        lengthSum (K + P) a b = lengthSum M a b + 2*k*inside S a b := by
      have hadd (A B : Multiset (Finset V)) :
          lengthSum (A+B) a b = lengthSum A a b + lengthSum B a b := by
        simp [lengthSum,Multiset.map_add,Multiset.sum_add]
      have hrep : lengthSum R a b = k * across S a b := by simp [lengthSum,R]
      rw [← hsum,hadd,hadd,hrep,hl a b hab]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        simp [inside,across,ha,hb]
      omega
    obtain ⟨he',hgoal⟩ := shift_price hx hk S hS.1 hs.proper.2 M (K + P) hcard hlen he
    have hfR : R.filter large = R := Multiset.filter_eq_self.mpr fun T hT => by
      obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hT
      exact hs
    have hlt : ((K + P).filter large).card < n := by
      rw [hf,← hd,← hsum,Multiset.filter_add,hfR,Multiset.card_add]
      simp [R,hk]
    obtain ⟨J, hmJ, hcJ, heJ, hredJ, hlargeJ, hind, hgapJ⟩ :=
      ih _ hlt (K + P) hm' hc' he' rfl
    refine ⟨J, hmJ, hcJ, heJ, hredJ, hlargeJ, hgoal ∘ hind, ?_⟩
    rw [hgapJ, hcard, ceilDiv_add_mul M.card (S.card - 1) k hk, Nat.mul_add]
    have hle : M.card ≤ k * (M.card ⌈/⌉ k) :=
      (ceilDiv_le_iff_le_mul hk).mp le_rfl
    omega

theorem canonical_iff {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (r : V) :
    Denominator k x ↔
      ∀ (M : Multiset (Finset V)),
        (∀ S ∈ M, S.Nonempty ∧ r ∉ S) →
        (∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
        (∀ a b, Even (lengthSum M a b)) →
        (∀ S, M.count S < 2 * k) →
        (∀ S, large S → M.count S < k) →
        ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x := by
  rw [denominator_iff_laminar hx hn hk r]
  refine ⟨fun h M hm hc he _ _ => h M hm hc he, ?_⟩
  intro h M hm hc he
  obtain ⟨K, hmK, hcK, heK, hredK, hlargeK, himp, _⟩ :=
    canonical_subtrees_gap hx hk r M hm hc he
  exact himp (h K hmK hcK heK hredK hlargeK)

/-- Each violated tree inequality has a canonical violation with the same rounding gap. -/
theorem canonical_violation {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    {k : ℕ} (hk : 0 < k) (r : V) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum L a b))
    (hfail : ¬ ((L.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice L k) x) :
    ∃ M : Multiset (Finset V),
      (∀ S ∈ M, S.Nonempty ∧ r ∉ S) ∧
      (∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      (∀ a b, Even (lengthSum M a b)) ∧
      (∀ S, M.count S < 2 * k) ∧
      (∀ S, large S → M.count S < k) ∧
      ¬ ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x ∧
      k * (M.card ⌈/⌉ k) - M.card = k * (L.card ⌈/⌉ k) - L.card := by
  obtain ⟨T, hcardT, hmT, hcT, heT, hobjT⟩ := tree_uncross hx hk r L hL he
  have hfailT : ¬ ((T.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice T k) x := by
    intro hT
    apply hfail
    rw [← hcardT]
    exact hT.trans hobjT
  obtain ⟨M, hmM, hcM, heM, hredM, hlargeM, himp, hgapM⟩ :=
    canonical_subtrees_gap hx hk r T hmT hcT heT
  refine ⟨M, hmM, hcM, heM, hredM, hlargeM, ?_, ?_⟩
  · exact fun hM => hfailT (himp hM)
  · rw [hgapM, hcardT]

#print axioms canonical_iff
#print axioms canonical_violation
end HalfCuts
