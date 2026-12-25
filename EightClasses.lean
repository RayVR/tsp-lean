import CycleClassShift

/-!
# Eight even classes from a prescribed three-bit flow

Each edge has two different labels. The indicator of each label is an even
subgraph. The three-bit sum of the two labels is the prescribed flow value.
-/

namespace RailBridge.CycleClasses

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

def mark (x : Word) : Word → ZMod 2 := Pi.single x 1

/-- The two labels specify the two classes of each edge.
The vector equation gives even degree separately for every class. -/
def DoubleCover (R : Equiv.Perm (I × Bool)) (a b : I → Word) : Prop :=
  (∀ i, a i ≠ b i) ∧ ∀ p, around R (fun q => mark (a q.1) + mark (b q.1)) p = 0

omit [Fintype I] [DecidableEq I] in
theorem DoubleCover.even {a b : I → Word} (h : DoubleCover R a b) (p) (s : Word) :
    around R (fun q => if a q.1 = s ∨ b q.1 = s then (1 : ZMod 2) else 0) p = 0 := by
  have hi (i) : (if a i = s ∨ b i = s then (1 : ZMod 2) else 0) =
      (mark (a i) + mark (b i)) s := by
    by_cases ha : a i = s
    · have hb : b i ≠ s := fun e => h.1 i (ha.trans e.symm)
      simp [mark,Pi.single_apply,ha,hb,Ne.symm hb]
    simp [mark,Pi.single_apply,ha,Ne.symm ha,eq_comm]
  simp only [around,hi]
  exact congrFun (h.2 p) s

private def decode : (Word → ZMod 2) →ₗ[ZMod 2] Word where
  toFun d := ∑ v, d v • v
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,mul_smul]

private theorem decode_mark (s : Word) : decode (mark s) = s := by
  change ∑ v, mark s v • v = s
  simp [mark,Pi.single_apply,ite_smul]

omit [Fintype I] [DecidableEq I] in
theorem DoubleCover.flow {a b : I → Word} (h : DoubleCover R a b) (p) :
    around R (fun q => a q.1 + b q.1) p = 0 := by
  simpa only [around,map_add,decode_mark,map_zero] using congrArg decode (h.2 p)

private theorem same_marks {x y z w : Word} (h : x + y = z + w) (hu : x = z ∨ x = w) :
    mark x + mark y = mark z + mark w := by
  rcases hu with rfl|rfl
  · rw [add_left_cancel h]
  rw [add_comm] at h
  rw [add_right_cancel h,add_comm]

/-- The translation step for a cubic graph keeps the edge values.
The rotation has one triangle for each vertex of the cubic graph. -/
theorem realize (hR : ∀ p, R (R (R p)) = p) {f : I → Word}
    (hf : ∀ i, f i ≠ 0) (hs : ∀ p, around R (fun q => f q.1) p = 0) :
    ∃ a b, DoubleCover R a b ∧ ∀ i, a i + b i = f i := by
  obtain ⟨t,ε,ht,hε⟩ := shifts hR hf hs
  let u (p) := t p + f (R p).1
  have pair (p) : u p + u (R p) = f p.1 := by
    have he := hs p
    unfold around at he
    rw [add_assoc] at he
    simp only [u,ht]
    rw [add_add_add_comm,cancel,zero_add]
    exact (equal_of_zero he).symm
  have flip (i) : u (i,true) + u (i,false) = ε i • f i := by
    unfold u
    rw [add_add_add_comm,← hε,← add_assoc,cancel,zero_add]
  let a (i) := u (i,true)
  let b (i) := u (R (i,true))
  have hp (i) : a i + b i = f i := pair _
  have sides (q : I × Bool) :
      mark (a q.1) + mark (b q.1) = mark (u q) + mark (u (R q)) := by
    apply same_marks ((hp q.1).trans (pair q).symm)
    rcases q with ⟨i,_|_⟩
    · have he := flip i
      rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) (ε i) with h|h
      · rw [h,zero_smul] at he
        exact .inl (equal_of_zero he)
      rw [h,one_smul,← pair (i,false),add_comm (u (i,false))] at he
      exact .inr (add_right_cancel he)
    exact .inl rfl
  refine ⟨a,b,⟨?_,?_⟩,hp⟩
  · intro i he
    exact hf i ((hp i).symm.trans (by rw [he,cancel]))
  intro p
  simp only [around,sides,hR]
  rw [add_assoc (mark (u p)) (mark (u (R p))),← add_assoc (mark (u (R p))),
    cancel,zero_add,add_comm (mark (u (R (R p)))) (mark (u p)),cancel]

#print axioms DoubleCover.even
#print axioms DoubleCover.flow
#print axioms realize

end RailBridge.CycleClasses
