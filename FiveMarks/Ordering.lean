import FiveMarks.Directions
import LinkPaths.Balance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/-!
# Number the five marks

Use the partition with balanced counts. Give the class with one
mark the last color. The other classes have two marks each.
-/

namespace RailBridge.FiveMarks
open Finset

variable {E V : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : E → Fin 3} {M : Finset E}

private theorem number (n : Fin 3 → ℕ) (hs : n 0 + n 1 + n 2 = 5)
    (hb : ∀ i j, n i ≤ n j + 1) :
    ∃ u : Equiv.Perm (Fin 3), ∀ i, n (u i) = Fintype.card {j // initial j = i} := by
  have size : ∀ i, Fintype.card {j // initial j = i} = ![2,2,1] i := by decide +kernel
  have h₁ := hb 0 1
  have h₂ := hb 0 2
  have h₃ := hb 1 0
  have h₄ := hb 1 2
  have h₅ := hb 2 0
  have h₆ := hb 2 1
  by_cases a : n 0 = 1
  · refine ⟨Equiv.swap 0 2,?_⟩
    intro i
    rw [size]
    fin_cases i <;> simp [Equiv.swap_apply_def] <;> omega
  by_cases b : n 1 = 1
  · refine ⟨Equiv.swap 1 2,?_⟩
    intro i
    rw [size]
    fin_cases i <;> simp [Equiv.swap_apply_def] <;> omega
  refine ⟨Equiv.refl _,?_⟩
  intro i
  rw [size]
  fin_cases i <;> simp <;> omega

/-- Number the marks in an order with specified class sizes. -/
theorem assign {d : ℕ} (w : Fin d → Fin 3)
    (hn : ∀ n : Fin 3 → ℕ, n 0 + n 1 + n 2 = d → (∀ i j, n i ≤ n j + 1) →
      ∃ u : Equiv.Perm (Fin 3), ∀ i, n (u i) = Fintype.card {j // w j = i})
    (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : M.card = d) :
    ∃ (q : E → Fin 3) (m : Fin d → E), (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      Function.Injective m ∧ univ.image m = M ∧ ∀ i, q (m i) = w i := by
  obtain ⟨q,hq,hb⟩ := Precolor.equitable M hp
  let n (i) := (M.filter fun e => q e = i).card
  have hs : n 0 + n 1 + n 2 = d := by
    simpa only [Fin.sum_univ_three,n,hm] using
      (card_eq_sum_card_fiberwise (s := M) (t := univ) (f := q) (fun _ _ => mem_univ _)).symm
  obtain ⟨u,hu⟩ := hn n hs hb
  let L (i) := M.filter fun e => q e = u i
  let f (i) : {j // w j = i} ≃ ↥(L i) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe]; exact (hu i).symm)
  let m (j) := (f (w j) ⟨j,rfl⟩).val
  have he (j) : m j ∈ M ∧ q (m j) = u (w j) :=
    mem_filter.mp (f (w j) ⟨j,rfl⟩).property
  have hi : Function.Injective m := by
    intro i j h
    have ha := u.injective ((he i).2.symm.trans ((congrArg q h).trans (he j).2))
    have hb (b) (h₁ : w i = b) (h₂ : w j = b)
        (h₃ : (f b ⟨i,h₁⟩).val = (f b ⟨j,h₂⟩).val) : i = j :=
      congrArg Subtype.val ((f b).injective (Subtype.ext h₃))
    apply hb (w j) ha rfl
    have ht (b) (hu : w i = b) : (f b ⟨i,hu⟩).val = m i := by subst b; rfl
    rw [ht]
    exact h
  refine ⟨u.symm ∘ q,m,?_,hi,?_,?_⟩
  · intro i
    convert hq (u i) using 1
    ext e
    simp [Equiv.symm_apply_eq]
  · apply eq_of_subset_of_card_le
    · intro e hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact (he i).1
    rw [hm,card_image_of_injective _ hi]
    simp
  intro i
  exact u.symm_apply_eq.mpr (he i).2

theorem numbered (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : M.card = 5) :
    ∃ (q : E → Fin 3) (m : Fin 5 → E), (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      Function.Injective m ∧ univ.image m = M ∧ ∀ i, q (m i) = initial i :=
  assign initial number hp hm

#print axioms numbered

end RailBridge.FiveMarks
