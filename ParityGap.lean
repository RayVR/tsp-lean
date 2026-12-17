import NearestSigns
import XorKernel

/-!
# A gap in the parity equations

All Boolean assignments violate a linear number of equations.
A normalized linear functional is positive on squares of degree-bounded functions.
The functional gives value zero to each low-degree Boolean event that requires a specified violation.
-/

namespace XorTour
open XorExpansion XorMoments XorCharacters Finset
open scoped symmDiff

private theorem boundary_mem {I V : Type} [DecidableEq I] [DecidableEq V]
    (r : I → Finset V) (S : Finset I) (v : V) :
    v ∈ boundary r S ↔ Odd (S.filter fun i => v ∈ r i).card := by
  induction S using Finset.induction_on with
  | empty =>
    have h : boundary r ∅ = ∅ := by rw [boundary,sum_empty]; rfl
    simp [h]
  | @insert i S hi ih =>
    have h : boundary r (insert i S) = r i ∆ boundary r S := by
      rw [boundary,sum_insert hi]
      rfl
    rw [h,Finset.mem_symmDiff,filter_insert]
    by_cases hv : v ∈ r i
    · have hnot : i ∉ S.filter fun a => v ∈ r a := by simp [hi]
      simp [hv,hnot,ih,Nat.odd_add_one]
    · simp [hv,ih]

variable {n d : ℕ}

private theorem expand (hsize : 2^65*(8*d) ≤ n) [NeZero n] :
    ∃ P : Ports n, Expands d (row P) := by
  obtain ⟨P,hp⟩ := regular_expansion n
  refine ⟨P,fun S hS => ?_⟩
  refine (hp S ((Nat.mul_le_mul_left _ hS).trans hsize)).trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card
  intro v hv
  exact (boundary_mem (row P) S v).mpr (mem_filter.mp hv).2

theorem parity_character (P : Ports n) (i : Eqn n) (x : Var n → Bool) :
    character (row P i) x = spin (parity P x i) := by
  rw [character,row,prod_image (port_inj P i).injOn,Fin.prod_univ_three,parity]
  generalize x (port P i 0) = a
  generalize x (port P i 1) = b
  generalize x (port P i 2) = c
  cases a <;> cases b <;> cases c <;> norm_num [spin]

private theorem vanishes {P : Ports n} {b : Eqn n → Bool}
    (hd : 3 ≤ d) (hexp : Expands d (row P)) (i : Eqn n)
    {f : (Var n → Bool) → ℝ} (hf : f ∈ degreeSpace d) (hb : ∀ x, f x = 0 ∨ f x = 1)
    (hzero : ∀ x, parity P x i = b i → f x = 0) :
    functional d (row P) (fun j => spin (b j)) f = 0 := by
  let s := fun j => spin (b j)
  let μ := functional d (row P) s
  let E : (Var n → Bool) → ℝ := (1/2:ℝ) • (1 - s i • character (row P i))
  have hE : E ∈ degreeSpace d := by
    have hone : (1 : (Var n → Bool) → ℝ) ∈ degreeSpace d := by
      rw [← character_empty]
      exact character_mem_degreeSpace (by simp)
    have hr : character (row P i) ∈ degreeSpace d :=
      character_mem_degreeSpace (by rwa [row_card])
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hone (Submodule.smul_mem _ _ hr))
  have hμ : μ E = 0 := by
    simp only [μ,E,map_smul,map_sub,functional_one _ _ _ hexp,
      functional_equation (show 1 ≤ d by omega) hexp i,smul_eq_mul]
    simp [s,spin_sq]
  have hpos := functional_square_nonneg_of_expands hexp (sign := s) (fun _ => spin_sq _)
  have he (x) : E x = if parity P x i = b i then 0 else 1 := by
    simp only [E,Pi.smul_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul,parity_character,s]
    cases parity P x i <;> cases b i <;> norm_num
  have hfe : f ^ 2 = f := by
    ext x
    rcases hb x with h|h <;> simp [h]
  have hdiff : (E - f)^2 = E - f := by
    ext x
    simp only [Pi.pow_apply,Pi.sub_apply,he]
    split
    · rename_i h
      simp [hzero _ h]
    · rcases hb x with h|h <;> simp [h]
  have h₁ : 0 ≤ μ (f^2) := hpos f hf
  have h₂ : 0 ≤ μ ((E-f)^2) := hpos _ (Submodule.sub_mem _ hE hf)
  rw [hfe] at h₁
  rw [hdiff,map_sub,hμ,zero_sub] at h₂
  exact le_antisymm (neg_nonneg.mp h₂) h₁

/-- The same bounded-degree equations give an integral lower bound and a positive functional. -/
theorem parity_gap [NeZero n] (hd : 3 ≤ d) (hsize : 2^65*(8*d) ≤ n) :
    ∃ (P : Ports n) (b : Eqn n → Bool) (μ : ((Var n → Bool) → ℝ) →ₗ[ℝ] ℝ),
      n ≤ (univ.filter fun i => b i = true).card ∧
      (∀ x, (univ.filter fun i => b i = true).card ≤
        (univ.filter fun i => parity P x i ≠ b i).card) ∧ μ 1 = 1 ∧
      (∀ f ∈ degreeSpace d, 0 ≤ μ (f^2)) ∧
      ∀ (i : Eqn n) (f : (Var n → Bool) → ℝ), f ∈ degreeSpace d →
        (∀ x, f x = 0 ∨ f x = 1) → (∀ x, parity P x i = b i → f x = 0) → μ f = 0 := by
  obtain ⟨P,hP⟩ := expand hsize
  obtain ⟨b,hb⟩ := distant_signs (NeZero.pos n) (by simp [Eqn,Fintype.card_prod])
    (by simp [Var,Fintype.card_prod]) (parity P)
  obtain ⟨b,hweight,hmin⟩ := nearest_signs P b hb
  refine ⟨P,b,functional d (row P) (fun i => spin (b i)),hweight,hmin,functional_one _ _ _ hP,
    functional_square_nonneg_of_expands hP (fun i => spin_sq _),?_⟩
  exact fun i _ hf h01 hz => vanishes hd hP i hf h01 hz

#print axioms parity_gap
end XorTour
