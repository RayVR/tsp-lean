import PartitionCuts

/-!
# Oriented cut certificate from blocks

Each block gives one cut for its union and one cut for the complement
of each piece. The union cut has the outer weight. The complement cut
of each piece has the piece weight.
-/

namespace FractionalCuts
open Finset

/-- Make an oriented cut certificate from a family of blocks. -/
theorem block_certificate {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (B : I → Finset (Finset V)) (g w : I → ℝ) (R d : V → V → ℝ)
    (ht : ∀ i, LargeSide (covered (B i))) (hb : ∀ i, ∀ A ∈ B i, LargeSide Aᶜ)
    (hg : ∀ i, 0 ≤ g i) (hw : ∀ i, 0 ≤ w i) (hr : ∀ a b, 0 ≤ R a b)
    (hp : ∀ a b, d a b = R a b + (∑ i, blockPrice (B i) (g i) (w i) a b) / 2)
    (hs : ∀ v a b, a ≠ b →
      (∑ i, blockTurn (B i) (g i) (w i) v a b) ≤ R v a + R v b + R a b) :
    ∃ (S : (Σ i : I, Option ↥(B i)) → Finset V) (p : (Σ i : I, Option ↥(B i)) → ℝ),
      OrientedBound S p R d ∧ (∑ j, p j) = ∑ i, (g i + (B i).card * w i) := by
  let S : (Σ i : I, Option ↥(B i)) → Finset V
    | ⟨i, none⟩ => covered (B i)
    | ⟨i, some A⟩ => A.valᶜ
  let p : (Σ i : I, Option ↥(B i)) → ℝ
    | ⟨i, none⟩ => g i
    | ⟨i, some _⟩ => w i
  refine ⟨S, p, ⟨?_, ?_, hr, ?_, ?_⟩, ?_⟩
  · rintro ⟨i, none | A⟩
    · exact ht i
    · exact hb i A.val A.property
  · rintro ⟨i, none | _⟩
    · exact hg i
    · exact hw i
  · intro a b
    rw [hp a b]
    congr 2
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option, blockPrice]
    congr 1
    exact (Finset.sum_coe_sort (B i) (fun A => w i * CutObjectives.delta Aᶜ a b)).symm
  · intro v a b hab
    have hsum : (∑ j, p j * signTurn (S j) v a b) =
        ∑ i, blockTurn (B i) (g i) (w i) v a b := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_option, blockTurn]
      congr 1
      exact Finset.sum_coe_sort (B i) (fun A => w i * signTurn Aᶜ v a b)
    rw [hsum]
    exact hs v a b hab
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option]
    congr 1
    rw [Finset.sum_coe_sort (B i) (fun _ => w i), sum_const, nsmul_eq_mul]

#print axioms block_certificate

end FractionalCuts
