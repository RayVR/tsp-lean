import PermutationCost
import MixedFarkas

/-!
# A price test for real assignments

Apply the finite alternative to the row and column prices and a
nonnegative scale. The multipliers form a doubly stochastic matrix.
The Birkhoff theorem gives a permutation with no increase in cost.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

open Matrix Layers
open scoped Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {B : ℝ}

omit [DecidableEq V] in
private theorem scale_prices {c : V → V → ℝ}
    (h : ∀ p q : V → ℝ, (∀ i j, p i ≤ c i j + q j) → (∑ i, p i) - (∑ i, q i) ≤ B)
    (t : ℝ) (ht : 0 ≤ t) (p q : V → ℝ) (hp : ∀ i j, p i ≤ c i j * t + q j) :
    (∑ i, p i) - (∑ i, q i) ≤ B * t := by
  rcases ht.eq_or_lt with he|he
  · subst t
    rw [mul_zero,sub_nonpos]
    exact sum_le_sum fun i _ => by simpa using hp i i
  have hh := h (fun i => p i / t) (fun i => q i / t) (fun i j => by
    rw [div_le_iff₀ he,add_mul,div_mul_cancel₀ _ he.ne']
    exact hp i j)
  rwa [← sum_div,← sum_div,← sub_div,div_le_iff₀ he] at hh

/-- Row and column bounds suffice. The prices of the entries can be arbitrary reals. -/
theorem perm_of_prices {c : V → V → ℝ}
    (h : ∀ p q : V → ℝ, (∀ i j, p i ≤ c i j + q j) → (∑ i, p i) - (∑ i, q i) ≤ B) :
    ∃ P : Equiv.Perm V, (∑ i, c i (P i)) ≤ B := by
  let g : Unit ⊕ (V × V) → Unit ⊕ V ⊕ V → ℝ
    | .inl _,.inl _ => 1
    | .inl _,.inr _ => 0
    | .inr e,.inl _ => c e.1 e.2
    | .inr e,.inr (.inl i) => if i = e.1 then -1 else 0
    | .inr e,.inr (.inr j) => if j = e.2 then 1 else 0
  let z : Unit → Unit ⊕ V ⊕ V → ℝ
    | _,.inl _ => -B
    | _,.inr (.inl _) => 1
    | _,.inr (.inr _) => -1
  have hh (u : Unit ⊕ V ⊕ V → ℝ) (hu : ∀ e, 0 ≤ g e ⬝ᵥ u) :
      ∃ j, z j ⬝ᵥ u ≤ 0 := by
    have ht : 0 ≤ u (.inl ()) := by
      simpa [dotProduct,g,Fintype.sum_sum_type] using hu (.inl ())
    have hm (i j) : u (.inr (.inl i)) ≤ c i j * u (.inl ()) + u (.inr (.inr j)) := by
      have hd := hu (.inr (i,j))
      simp [dotProduct,g,Fintype.sum_sum_type,ite_mul] at hd
      linarith only [hd]
    have hr := scale_prices h _ ht _ _ hm
    refine ⟨(),?_⟩
    simp [dotProduct,z,Fintype.sum_sum_type]
    linarith only [hr]
  obtain ⟨w,a,hw,_,ha,he⟩ := MixedFarkas.mixed_alternative g z hh
  rw [Fintype.sum_unique] at ha
  let M := Matrix.of fun i j => w (.inr (i,j))
  have hM : M ∈ doublyStochastic ℝ V := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => hw _,?_,?_⟩
    · intro i
      have hi := he (.inr (.inl i))
      simp only [Fintype.sum_unique,ha,Fintype.sum_sum_type,Fintype.sum_prod_type,g,z] at hi
      rw [sum_comm] at hi
      simp [mul_ite] at hi
      simp only [M,Matrix.of_apply]
      linarith only [hi]
    intro j
    have hj := he (.inr (.inr j))
    simp [Fintype.sum_unique,ha,Fintype.sum_sum_type,Fintype.sum_prod_type,g,z,mul_ite] at hj
    simp only [M,Matrix.of_apply]
    linarith only [hj]
  obtain ⟨P,hP⟩ := perm_le_fractional c hM
  refine ⟨P,hP.trans ?_⟩
  have hc := he (.inl ())
  simp [Fintype.sum_unique,ha,Fintype.sum_sum_type,Fintype.sum_prod_type,g,z] at hc
  simp only [M,Matrix.of_apply]
  linarith only [hc,hw (.inl ())]

#print axioms perm_of_prices

end
end RailBridge.Residues
