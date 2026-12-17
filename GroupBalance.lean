import DoubleBlocks

/-!
# Equal group counts for all assignments

Each node that is not a clause is in the same group in the two copies.
Each selector clause is in its equation group in the two copies.
Each variable clause is in its variable group in one copy and in its equation group in the other copy.
-/

namespace DoubleOrder
open XorTour XorExpansion Finset

private theorem flip_false {V : Type} (f : V → Bool) : flip false f = f := by
  funext v
  simp [flip]

private theorem bit_flip_true {n : ℕ} (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool)
    (i : Eqn n) (t : Fin 3) :
    bit (flip true b i) (chosen P (flip true x) i) t = !(bit (b i) (chosen P x i) t) := by
  fin_cases t <;> simp only [bit, chosen, flip]
  · cases x (port P i 0) <;> rfl
  · cases x (port P i 1) <;> rfl
  · cases x (port P i 0) <;> cases x (port P i 1) <;> cases b i <;> rfl

private theorem groupAt_clause_some {n : ℕ} (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool)
    (c : Bool) (i : Eqn n) (t : Fin 3) :
    groupAt P b x (c, .clause (i, some t)) =
      if bit (flip c b i) (chosen P (flip c x) i) t then .inr i else .inl (port P i t) := by
  simp only [groupAt, block, raw, place]
  cases h : bit (flip c b i) (chosen P (flip c x) i) t <;> simp [group]

private theorem pair_sum_clause_some {n : ℕ} (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool)
    (L : Group n → Prop) [DecidablePred L] (i : Eqn n) (t : Fin 3) :
    (∑ c : Bool, if L (groupAt P b x (c, .clause (i, some t))) then (1 : ℕ) else 0) =
    (if L (.inr i) then 1 else 0) + (if L (.inl (port P i t)) then 1 else 0) := by
  rw [Fintype.sum_bool]
  simp only [groupAt_clause_some, bit_flip_true, flip_false]
  cases bit (b i) (chosen P x i) t
  · simp
  · simp [Nat.add_comm]

theorem group_balance {n : ℕ} (P : Ports n) (b : Eqn n → Bool) (x y : Var n → Bool)
    (L : Group n → Prop) [DecidablePred L] :
    (univ.filter fun z : Point n => L (groupAt P b x z)).card =
    (univ.filter fun z : Point n => L (groupAt P b y z)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases u with
  | clause q =>
    rcases q with ⟨i, _ | t⟩
    · rfl
    · rw [pair_sum_clause_some, pair_sum_clause_some]
  | _ => rfl

#print axioms group_balance

end DoubleOrder
