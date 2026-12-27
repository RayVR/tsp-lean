import BalancedTurns.Opening
import TurnJoins.Alignment

/-!
# Align the two temporary edges

A single comparison suffices. Repetition gives equal list lengths.
Match the equal pairs and the unequal pairs in separate groups.
Then exchange colors in each sample as necessary.
-/

namespace RailBridge.FactorSwap
open Finset Paired
noncomputable section

variable {V W E J K : Type} [DecidableEq V] [DecidableEq W] [Fintype E] [DecidableEq E]
    [Fintype J] [Fintype K] {g h : E → V × V} {g' h' : E → W × W}
    {X : Finset E} {a b : E} {m n : ℕ} {x : J → E → Bool} {y : K → E → Bool}

omit [Fintype E] [DecidableEq E] in
private theorem same_count (a b : E) (x : J → E → Bool) (s : Bool) :
    (univ.filter fun j => (x j a ^^ x j b) = s).card =
      if s then ∑ j, jump (x j a) (x j b) else Fintype.card J - ∑ j, jump (x j a) (x j b) := by
  classical
  have h : (∑ j, jump (x j a) (x j b)) =
      (univ.filter fun j => (x j a ^^ x j b) = true).card := by
    rw [card_filter]
    refine sum_congr rfl fun j _ => ?_
    cases x j a <;> cases x j b <;> rfl
  rw [h]
  cases s
  · rw [show (univ.filter fun j => (x j a ^^ x j b) = false) =
        (univ.filter fun j => (x j a ^^ x j b) = true)ᶜ by ext; simp,card_compl]
    rfl
  rfl

omit [Fintype E] [DecidableEq E] in
private theorem align_two (hc : Fintype.card J = Fintype.card K)
    (hs : (∑ j, jump (x j a) (x j b)) = ∑ j, jump (y j a) (y j b)) :
    ∃ (e : J ≃ K) (z : J → Bool), ∀ j, (x j a ^^ z j) = y (e j) a ∧
      (x j b ^^ z j) = y (e j) b := by
  let l := fun j => x j a ^^ x j b
  let r := fun j => y j a ^^ y j b
  let t (s) : {j // l j = s} ≃ {j // r j = s} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simp only [l,r,same_count,hc,hs])
  let e := Equiv.ofFiberEquiv t
  refine ⟨e,fun j => x j a ^^ y (e j) a,fun j => ?_⟩
  exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) →
    (a ^^ (a ^^ c)) = c ∧ (b ^^ (a ^^ c)) = d by decide) _ _ _ _ (Equiv.ofFiberEquiv_map t j).symm

theorem PairOpening.align (hg : Quartic g) (hu : PairOpening g X a b h)
    (hv : PairOpening g' X a b h') :
    ∃ (J : Type) (_ : Fintype J) (m : ℕ) (x y : J → E → Bool),
      TurnList g X m x ∧ TurnList g' X m y ∧
      (∀ P, (∑ j, pairCost h (x j) P) ≤ 199*m*P.card) ∧
      (∀ P, (∑ j, pairCost h' (y j) P) ≤ 199*m*P.card) ∧
      (∀ j, x j a = y j a ∧ x j b = y j b) ∧
      680*m ≤ ∑ j, jump (y j a) (y j b) := by
  obtain ⟨J,_,m,x,hx,dx,px⟩ := hu
  obtain ⟨K,_,n,y,hy,dy,py⟩ := hv
  obtain ⟨l,hl⟩ := hx.times px hy.pos
  obtain ⟨u,hu⟩ := hy.times py hx.pos
  rw [mul_comm n m] at u hu
  have h : (∑ j : J × Fin n, jump (x j.1 a) (x j.1 b)) =
      ∑ j : K × Fin m, jump (y j.1 a) (y j.1 b) := by
    simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← mul_sum,dx,dy]
    ring
  obtain ⟨e,z,he⟩ := align_two (x := fun j : J × Fin n => x j.1)
    (y := fun j : K × Fin m => y j.1) (l.size.trans u.size.symm) h
  obtain ⟨t,h₁⟩ := l.reverse hg hl z
  obtain ⟨w,h₂⟩ := u.permute hu e
  refine ⟨_,inferInstance,_,_,_,t,w,h₁,h₂,he,?_⟩
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun i => jump (y i.1 a) (y i.1 b))]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,dy]
  rw [mul_left_comm m]
  exact Nat.mul_le_mul_right (m*n) (by omega)

#print axioms PairOpening.align


end
end RailBridge.FactorSwap
