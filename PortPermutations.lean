import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic

/-!
# Two permutations of paired ports

A permutation of two ports at each label splits into two label permutations.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem portSet_card (S : Finset I) :
    (univ.filter fun x : I × Bool ↦ x.1 ∈ S).card = 2 * S.card := by
  have heq : (univ.filter fun x : I × Bool ↦ x.1 ∈ S) = S ×ˢ univ := by
    ext x
    simp
  rw [heq, card_product]
  simp [mul_comm]

/-- A permutation of paired ports gives two permutations of their labels. -/
theorem port_permutations (C : Equiv.Perm (I × Bool)) :
    ∃ (A B : Equiv.Perm I) (p q : I → Bool),
      (∀ i, C (i, p i) = (A i, q (A i))) ∧
      ∀ i, C (i, !p i) = (B i, !q (B i)) := by
  classical
  let related (i j : I) : Prop := ∃ b c : Bool, C (i, b) = (j, c)
  have hhall (S : Finset I) :
      S.card ≤ (univ.filter fun j ↦ ∃ i ∈ S, related i j).card := by
    let P := univ.filter fun x : I × Bool ↦ x.1 ∈ S
    let N := univ.filter fun j ↦ ∃ i ∈ S, related i j
    have himage : P.image C ⊆ univ.filter fun x : I × Bool ↦ x.1 ∈ N := by
      intro x hx
      obtain ⟨y, hyP, rfl⟩ := mem_image.mp hx
      have hyS : y.1 ∈ S := by simpa [P] using hyP
      have hrel : related y.1 (C y).1 :=
        ⟨y.2, (C y).2, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      exact mem_filter.mpr ⟨mem_univ _, y.1, hyS, hrel⟩
    have hcardImage : (P.image C).card = P.card := card_image_iff.mpr
      (fun _ _ _ _ h ↦ C.injective h)
    have hcount : 2 * S.card ≤ 2 * N.card := by
      rw [← portSet_card S, ← portSet_card N]
      exact hcardImage.symm.le.trans (card_le_card himage)
    simpa [N] using (show S.card ≤ N.card by omega)
  obtain ⟨a, haInj, ha⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective related).mp hhall
  have haBij : Function.Bijective a :=
    (Fintype.bijective_iff_injective_and_card a).2 ⟨haInj, rfl⟩
  let A : Equiv.Perm I := Equiv.ofBijective a haBij
  have hwitness (i : I) : ∃ b c : Bool, C (i, b) = (A i, c) := by
    simpa only [A, Equiv.ofBijective_apply] using ha i
  let p : I → Bool := fun i ↦ Classical.choose (hwitness i)
  let r : I → Bool := fun i ↦ Classical.choose (Classical.choose_spec (hwitness i))
  have hselected (i : I) : C (i, p i) = (A i, r i) :=
    Classical.choose_spec (Classical.choose_spec (hwitness i))
  let q : I → Bool := fun j ↦ r (A.symm j)
  have hqA (i : I) : q (A i) = r i := by simp [q]
  let b : I → I := fun i ↦ (C (i, !p i)).1
  have hother (i : I) : C (i, !p i) = (b i, !q (b i)) := by
    let j := b i
    let t := (C (i, !p i)).2
    have ht : t ≠ q j := by
      intro htq
      have heq : (i, !p i) = (A.symm j, p (A.symm j)) := by
        apply C.injective
        rw [hselected, A.apply_symm_apply]
        exact Prod.ext rfl htq
      obtain ⟨hi, hh⟩ := Prod.mk.inj heq
      rw [← hi] at hh
      cases hp : p i <;> simp [hp] at hh
    have he : t = !q j := by
      cases ht' : t <;> cases hq' : q j <;> simp_all only [ht', hq', Bool.not_false, Bool.not_true]
    exact Prod.ext rfl he
  have hbInj : Function.Injective b := by
    intro i j hij
    have hpairs : (i, !p i) = (j, !p j) := by
      apply C.injective
      rw [hother i, hother j, hij]
    exact congrArg Prod.fst hpairs
  have hbBij : Function.Bijective b :=
    (Fintype.bijective_iff_injective_and_card b).2 ⟨hbInj, rfl⟩
  let B : Equiv.Perm I := Equiv.ofBijective b hbBij
  refine ⟨A, B, p, q, ?_, ?_⟩
  · intro i
    rw [hselected, hqA]
  · intro i
    simpa [B] using hother i

#print axioms RailBridge.port_permutations

end

end RailBridge
