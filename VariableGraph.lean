import ExactOne

/-!
# The directed graph of the parity equations

Each block has two terminals and sixteen positions on a path.
A guard is between two adjacent positions. Two vertices at each position have a direct reverse arc.
A forward traversal uses the clause vertex at each occurrence. A position without a clause has a direct arc.
-/

namespace XorTour
open XorExpansion

inductive Node (n : ℕ)
  | terminal (v : Block n) (side : Bool)
  | guardNode (v : Block n) (k : Fin 17)
  | left (w : Cell n)
  | right (w : Cell n)
  | clause (q : Clause n)
  deriving DecidableEq, Fintype

open Node

variable {n : ℕ}

/-- The two neighbors of a guard on a block path. -/
def prev (v : Block n) : Fin 17 → Node n :=
  Fin.cons (terminal v false) (fun j => right (v,j))

def post (v : Block n) : Fin 17 → Node n :=
  Fin.snoc (fun j => left (v,j)) (terminal v true)

@[simp] theorem prev_zero (v : Block n) : prev v 0 = terminal v false := rfl

@[simp] theorem prev_succ (v : Block n) (j : Fin 16) : prev v j.succ = right (v,j) := by
  simp [prev]

@[simp] theorem post_last (v : Block n) : post v (Fin.last 16) = terminal v true := by
  simp only [post,Fin.snoc_last]

@[simp] theorem post_cast (v : Block n) (j : Fin 16) : post v j.castSucc = left (v,j) := by
  simp [post]

noncomputable def blockNo (v : Block n) := (Fintype.equivFin (Block n) v).val

def adjacent (v w : Block n) : Prop :=
  blockNo v + 1 = blockNo w ∨
    (blockNo v + 1 = Fintype.card (Block n) ∧ blockNo w = 0)

variable (P : Ports n) (b : Eqn n → Bool)

/-- The unit arcs of the directed graph. -/
def Arc : Node n → Node n → Prop
  | guardNode v k, y => y = prev v k ∨ y = post v k
  | x, guardNode v k => x = prev v k ∨ x = post v k
  | right w, left u => w = u
  | left w, right u => w = u ∧ ¬∃ q, Attach P b w q
  | left w, clause q => Attach P b w q
  | clause q, right w => Attach P b w q
  | terminal v _, terminal u _ => adjacent v u
  | _,_ => False

theorem block_card (n : ℕ) : Fintype.card (Block n) = 67*n := by
  simp [Block,Var,Eqn,Pair,Fintype.card_sum,Fintype.card_prod]
  ring

theorem node_card (n : ℕ) : Fintype.card (Node n) = 3481*n := by
  let f : Node n ≃ (Block n × Bool) ⊕ (Block n × Fin 17) ⊕ Cell n ⊕ Cell n ⊕ Clause n :=
    { toFun := fun
        | terminal v t => .inl (v,t)
        | guardNode v k => .inr (.inl (v,k))
        | left w => .inr (.inr (.inl w))
        | right w => .inr (.inr (.inr (.inl w)))
        | clause q => .inr (.inr (.inr (.inr q)))
      invFun := Sum.elim (fun p => terminal p.1 p.2)
        (Sum.elim (fun p => guardNode p.1 p.2) (Sum.elim left (Sum.elim right clause)))
      left_inv := by intro u; cases u <;> rfl
      right_inv := by rintro (_|_|_|_|_) <;> rfl }
  rw [Fintype.card_congr f]
  simp only [Cell,Clause,Eqn,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    block_card,Fintype.card_fin,Fintype.card_bool]
  ring

theorem prev_kind (v : Block n) (k : Fin 17) :
    prev v k = terminal v false ∨ ∃ j, k = Fin.succ j ∧ prev v k = right (v,j) := by
  cases k using Fin.cases
  · exact .inl rfl
  · exact .inr ⟨_,rfl,prev_succ _ _⟩

theorem post_kind (v : Block n) (k : Fin 17) :
    post v k = terminal v true ∨ ∃ j, k = Fin.castSucc j ∧ post v k = left (v,j) := by
  cases k using Fin.lastCases
  · exact .inl (post_last _)
  · exact .inr ⟨_,rfl,post_cast _ _⟩

theorem prev_ne_post (v : Block n) (k : Fin 17) : prev v k ≠ post v k := by
  rcases prev_kind v k with h|⟨_,_,h⟩ <;>
    rcases post_kind v k with h'|⟨_,_,h'⟩ <;> rw [h,h'] <;> simp

theorem guard_out (v : Block n) (k : Fin 17) (u : Node n) :
    Arc P b (guardNode v k) u ↔ u = prev v k ∨ u = post v k := by
  rw [Arc]

theorem guard_in (v : Block n) (k : Fin 17) (u : Node n) :
    Arc P b u (guardNode v k) ↔ u = prev v k ∨ u = post v k := by
  cases u with
  | guardNode w l =>
    rw [guard_out]
    have hg (a z : Block n) (j i : Fin 17) : ¬(guardNode a j = prev z i ∨ guardNode a j = post z i) := by
      rcases prev_kind z i with h|⟨_,_,h⟩ <;>
        rcases post_kind z i with h'|⟨_,_,h'⟩ <;> simp [h,h']
    simp [hg]
  | _ => rfl

theorem arc_loopless (v : Node n) : ¬Arc P b v v := by
  cases v with
  | guardNode w l =>
    rw [guard_out]
    rcases prev_kind w l with h|⟨_,_,h⟩ <;>
      rcases post_kind w l with h'|⟨_,_,h'⟩ <;> simp [h,h']
  | terminal w t =>
    have hw : 67*n > 1 := by
      have h := Fintype.card_pos_iff.mpr (show Nonempty (Block n) from ⟨w⟩)
      rw [block_card] at h
      omega
    simp only [Arc,adjacent,block_card]
    omega
  | _ => simp [Arc]

#print axioms node_card
#print axioms arc_loopless

end XorTour
