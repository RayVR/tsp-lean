import PairedCover
import OrbitLength

/-!
# Three cities for each permutation position

A position has an entrance, a middle city and an exit.
The last arc goes to the entrance of the successor.
The sum of the three labels is the demand of the position.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

open Transport
variable {V I K : Type} {P Q R : Perm V} {a : V → K}

/-- Each step starts with a path of two edges. -/
def tri (P : Perm V) : Perm (V × Fin 3) where
  toFun
    | (v,0) => (v,1)
    | (v,1) => (v,2)
    | (v,2) => (P v,0)
  invFun
    | (v,0) => (P⁻¹ v,2)
    | (v,1) => (v,0)
    | (v,2) => (v,1)
  left_inv := by
    rintro ⟨v,i⟩
    fin_cases i
    · rfl
    · rfl
    · exact Prod.ext (P.symm_apply_apply _) rfl
  right_inv := by
    rintro ⟨v,i⟩
    fin_cases i
    · exact Prod.ext (P.apply_symm_apply _) rfl
    · rfl
    · rfl

@[simp] theorem tri_zero (P : Perm V) (v : V) : tri P (v,0) = (v,1) := rfl
@[simp] theorem tri_one (P : Perm V) (v : V) : tri P (v,1) = (v,2) := rfl
@[simp] theorem tri_two (P : Perm V) (v : V) : tri P (v,2) = (P v,0) := rfl
@[simp] theorem inv_zero (P : Perm V) (v : V) : (tri P)⁻¹ (v,0) = (P⁻¹ v,2) := rfl
@[simp] theorem inv_one (P : Perm V) (v : V) : (tri P)⁻¹ (v,1) = (v,0) := rfl
@[simp] theorem inv_two (P : Perm V) (v : V) : (tri P)⁻¹ (v,2) = (v,1) := rfl

theorem tri_ne (P : Perm V) (v : V × Fin 3) : tri P v ≠ v := by
  rcases v with ⟨v,i⟩
  fin_cases i <;> simp

theorem tri_power {n : ℕ} (hp : P ^ n = 1) : (tri P)^(3*n) = 1 := by
  have he (v : V) (i : Fin 3) : (tri P ^ 3) (v,i) = (P v,i) := by
    fin_cases i <;> rfl
  rw [pow_mul]
  have hh (v : V) (i : Fin 3) (m : ℕ) : ((tri P ^ 3)^m) (v,i) = ((P^m) v,i) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ',mul_apply,ih,he,pow_succ',mul_apply]
  ext ⟨v,i⟩ <;> simp [hh,hp]

theorem tri_relative {n : ℕ} (hp : (P⁻¹ * Q)^n = 1) : ((tri P)⁻¹ * tri Q)^n = 1 := by
  have he (v : V) (i : Fin 3) (m : ℕ) :
      (((tri P)⁻¹ * tri Q)^m) (v,i) = (if i = 2 then ((P⁻¹*Q)^m) v else v,i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_apply,ih,pow_succ']
      fin_cases i <;> simp
  ext ⟨v,i⟩ <;> simp [he,hp]

/-- Select one of the two permitted successors at each position. -/
def Choice (P Q R : Perm V) : Prop := ∀ v, R v = P v ∨ R v = Q v

theorem tri_choice (h : Choice P Q R) : Choice (tri P) (tri Q) (tri R) := by
  rintro ⟨v,i⟩
  fin_cases i <;> simp [h v]

private theorem at_entry {A : Type} {f : V × Fin 3 → A} (hf : ∀ v, f (tri P v) = f v)
    (v : V) (i : Fin 3) : f (v,i) = f (v,0) := by
  have h₁ : f (v,1) = f (v,0) := hf (v,0)
  have h₂ : f (v,2) = f (v,1) := hf (v,1)
  fin_cases i <;> simp [h₁,h₂]

theorem tri_links (h : Links P Q a) :
    Links (tri P) (tri Q) (fun p => a p.1) := by
  rintro k f hf hg ⟨v,i⟩ ⟨w,j⟩
  rw [at_entry hf v i,at_entry hf w j]
  exact h k (fun u => f (u,0)) (fun u => (hf (u,2)).trans (at_entry hf u 2))
    (fun u hu => (hg (u,2) hu).trans (at_entry hf u 2)) v w

def collapse (d : V × Fin 3 → I → 𝔽) (v : V) := ∑ i, d (v,i)

variable [Fintype V]

theorem collapse_zero {d : V × Fin 3 → I → 𝔽} (h : ∑ v, d v = 0) :
    ∑ v, collapse d v = 0 := by rwa [Fintype.sum_prod_type] at h

theorem tri_balanced {d : V × Fin 3 → I → 𝔽} (h : BalancedOn P (collapse d)) :
    BalancedOn (tri P) d := by
  intro i f hf
  have he := h i (fun v => f (v,0)) (fun v => (hf (v,2)).trans (at_entry hf v 2))
  rw [Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun v _ => ?_) he
  simp only [collapse,sum_apply,sum_mul]
  exact sum_congr rfl fun j _ => by rw [at_entry hf v j]

#print axioms tri_power
#print axioms tri_relative
#print axioms tri_links
#print axioms tri_balanced

end
end RailBridge.Lanes
