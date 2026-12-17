import VariableGraph

/-!
# Orders on the vertices of the directed graph

The direction of each block depends on the assignment.
The integer positions run from 0 to 66. Each clause occupies one of the sixteen optional positions.
All assignments use the same block order.
-/

namespace XorTour
open XorExpansion Node

noncomputable section
open scoped Classical

variable {n : ℕ}

/-- The next block in cyclic order. -/
def following (v : Block n) : Block n :=
  (Fintype.equivFin (Block n)).symm
    (if h : blockNo v + 1 < Fintype.card (Block n)
     then ⟨blockNo v + 1,h⟩
     else ⟨0,Fintype.card_pos_iff.mpr ⟨v⟩⟩)

theorem blockNo_lt (v : Block n) : blockNo v < Fintype.card (Block n) :=
  (Fintype.equivFin (Block n) v).isLt

theorem blockNo_injective : Function.Injective (blockNo (n := n)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

theorem following_adjacent (v : Block n) : adjacent v (following v) := by
  have hv := blockNo_lt v
  unfold adjacent
  have h : blockNo (following v) = if blockNo v + 1 < Fintype.card (Block n)
      then blockNo v + 1 else 0 := by
    unfold following
    simp only [blockNo,Equiv.apply_symm_apply]
    split <;> simp
  rw [h]
  split <;> omega

/-- The position of a vertex before the choice of path direction. -/
def raw (p : Clause n → Cell n) : Node n → Block n × ℕ
  | terminal v t => (v,if t then 66 else 0)
  | guardNode v k => (v,4*k.val+1)
  | left w => (w.1,4*w.2.val+2)
  | right w => (w.1,4*w.2.val+4)
  | clause q => ((p q).1,4*(p q).2.val+3)

theorem raw_le (p : Clause n → Cell n) (u : Node n) : (raw p u).2 ≤ 66 := by
  cases u <;> simp only [raw] <;> try split
  all_goals omega

/-- The two path directions use the same interval. -/
def rank (v : Block n) (dir : Bool) (i : ℕ) : ℕ :=
  67*blockNo v + (if dir then i else 66-i)

variable (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool)

def key (u : Node n) : ℕ :=
  let z := raw (place P b x) u
  rank z.1 (direction P x z.1) z.2

/-- A position has at most one clause. -/
def via (w : Cell n) (u : Node n) : Node n :=
  if h : ∃ q, place P b x q = w then clause h.choose else u

theorem via_eq {q : Clause n} {w : Cell n} (h : place P b x q = w) (u : Node n) :
    via P b x w u = clause q := by
  let he : ∃ t, place P b x t = w := ⟨q,h⟩
  rw [via,dif_pos he,(place_inj P b x) (he.choose_spec.trans h.symm)]

theorem via_none {w : Cell n} (h : ¬∃ q, place P b x q = w) (u : Node n) :
    via P b x w u = u := by rw [via,dif_neg h]

/-- The successor in the tour for a Boolean assignment. -/
def step : Node n → Node n
  | terminal v t =>
    if direction P x v = t then terminal (following v) (!(direction P x (following v)))
    else guardNode v (if t then Fin.last 16 else 0)
  | guardNode v k => if direction P x v then post v k else prev v k
  | left w => if direction P x w.1 then via P b x w (right w)
      else guardNode w.1 w.2.castSucc
  | right w => if direction P x w.1 then guardNode w.1 w.2.succ
      else via P b x w (left w)
  | clause q => let w := place P b x q
                if direction P x w.1 then right w else left w

end
end XorTour
