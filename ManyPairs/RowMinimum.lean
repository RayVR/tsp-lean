import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-!
# A minimum over lists with fixed edge counts
-/

namespace RailBridge.Paired
open Finset
open scoped Classical

private theorem sum_update_add {I A : Type} [Fintype I] [DecidableEq I]
    (Y : I → A) (i : I) (B : A) (g : A → ℕ) :
    (∑ j, g (Function.update Y i B j)) + g (Y i) =
      (∑ j, g (Y j)) + g B := by
  have hfun : (fun j => g (Function.update Y i B j)) =
      Function.update (fun j => g (Y j)) i (g B) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hji]
  have hu := sum_update_of_mem (mem_univ i) (fun j => g (Y j)) (g B)
  have he : (univ : Finset I) \ {i} = univ.erase i := by ext; simp
  rw [he] at hu
  rw [hfun, hu, ← sum_erase_add _ _ (mem_univ i)]
  omega

private theorem sum_double_update {I A : Type} [Fintype I] [DecidableEq I]
    (Y : I → A) (i j : I) (hij : i ≠ j) (A₀ B₀ : A) (g : A → ℕ) :
    (∑ l, g (Function.update (Function.update Y i A₀) j B₀ l)) +
        g (Y i) + g (Y j) =
      (∑ l, g (Y l)) + g A₀ + g B₀ := by
  have hj := sum_update_add (Function.update Y i A₀) j B₀ g
  have hi := sum_update_add Y i A₀ g
  simp only [Function.update_of_ne (Ne.symm hij)] at hj
  omega

/-- No exchange of two rows with the same joint edge counts can lower the total cost. -/
theorem row_minimum {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]
    (X : I → Finset E) (P : Finset E → Prop) (hp : ∀ i, P (X i))
    (f : Finset E → ℕ) :
    ∃ Y : I → Finset E,
      (∀ i, P (Y i)) ∧
      (∀ e, (∑ i, if e ∈ Y i then 1 else 0 : ℕ) =
        ∑ i, if e ∈ X i then 1 else 0) ∧
      ∀ i j, i ≠ j → ∀ A B : Finset E, P A → P B →
        (∀ e, (if e ∈ A then 1 else 0 : ℕ) + (if e ∈ B then 1 else 0) =
          (if e ∈ Y i then 1 else 0) + (if e ∈ Y j then 1 else 0)) →
        f (Y i) + f (Y j) ≤ f A + f B := by
  let C := (univ : Finset (I → Finset E)).filter fun Y =>
    (∀ i, P (Y i)) ∧
      ∀ e, (∑ i, if e ∈ Y i then 1 else 0 : ℕ) =
        ∑ i, if e ∈ X i then 1 else 0
  have hC : C.Nonempty := by
    exact ⟨X, mem_filter.mpr ⟨mem_univ _, hp, fun _ => rfl⟩⟩
  obtain ⟨Y, hY, hmin⟩ := exists_min_image C (fun Y => ∑ i, f (Y i)) hC
  have hrows : ∀ i, P (Y i) := (mem_filter.mp hY).2.1
  have hcounts : ∀ e, (∑ i, if e ∈ Y i then 1 else 0 : ℕ) =
      ∑ i, if e ∈ X i then 1 else 0 := (mem_filter.mp hY).2.2
  refine ⟨Y, hrows, hcounts, ?_⟩
  intro i j hij A B hA hB hpair
  let Z := Function.update (Function.update Y i A) j B
  have hZrows : ∀ l, P (Z l) := by
    intro l
    by_cases hlj : l = j
    · subst l
      simp [Z, hB]
    by_cases hli : l = i
    · subst l
      simp [Z, hij, hA]
    simp [Z, hlj, hli, hrows l]
  have hZcounts (e : E) :
      (∑ l, if e ∈ Z l then 1 else 0 : ℕ) =
        ∑ l, if e ∈ Y l then 1 else 0 := by
    have hsum := sum_double_update Y i j hij A B
      (fun S => if e ∈ S then 1 else 0)
    have hsum' :
        (∑ l, if e ∈ Z l then 1 else 0 : ℕ) +
            (if e ∈ Y i then 1 else 0) + (if e ∈ Y j then 1 else 0) =
          (∑ l, if e ∈ Y l then 1 else 0 : ℕ) +
            (if e ∈ A then 1 else 0) + (if e ∈ B then 1 else 0) := by
      simpa only [Z] using hsum
    have hpairs := hpair e
    omega
  have hZC : Z ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, hZrows, ?_⟩
    intro e
    exact (hZcounts e).trans (hcounts e)
  have htotal := hmin Z hZC
  have hsum := sum_double_update Y i j hij A B f
  have hsum' : (∑ l, f (Z l)) + f (Y i) + f (Y j) =
      (∑ l, f (Y l)) + f A + f B := by
    simpa only [Z] using hsum
  omega

#print axioms row_minimum

end RailBridge.Paired
