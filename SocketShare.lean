import SocketCapCut

namespace SquareAxes

open Finset

theorem share_eq_one_of_pos_le {c : Bool × Bool → Bool}
    (hp : 0 < share c) (hle : share c ≤ 1) : share c = 1 := by
  let z := fun p : Bool × Bool =>
    if p.1 then if p.2 then c (true,true) else c (true,false)
    else if p.2 then c (false,true) else c (false,false)
  have hcz : c = z := by
    funext p
    rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  rw [hcz] at hp hle ⊢
  have h : ∀ a b d e : Bool,
      let q := fun p : Bool × Bool =>
        if p.1 then if p.2 then a else b else if p.2 then d else e
      0 < share q → share q ≤ 1 → share q = 1 := by
    intro a b d e
    cases a <;> cases b <;> cases d <;> cases e <;>
      simp only [share,Fintype.sum_prod_type,Fintype.sum_bool,fee,next] <;>
      norm_num
  exact h _ _ _ _ hp hle

#print axioms share_eq_one_of_pos_le

end SquareAxes
