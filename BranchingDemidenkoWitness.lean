import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Infix

namespace BranchingDemidenkoWitness
abbrev V := Fin 8

def extra (a b : V) : Nat :=
  if (min a.val b.val, max a.val b.val) ∈ ([(0,2),(0,7),(2,6)] : List (ℕ × ℕ))
  then 2 else 0

def cost (a b : V) : Nat :=
  if a = b then 0 else
  (if a.val / 2 = b.val / 2 then 1
   else if a.val / 4 = b.val / 4 then 8 else 15) + extra a b

def ordered (a b c d : V) : Bool :=
  decide (cost a b + cost c d ≤ cost a c + cost b d)

def triples (d : V) : List V → Bool
  | [] => true
  | a :: l => (l.tails.all fun q => match q with
                  | [] => true
                  | b :: r => r.all fun c => ordered a b c d) && triples d l

def test : List V → Bool
  | [] => true
  | d :: l => triples d l.reverse && test l

def insert (x : V) : List V → List (List V)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insert x ys).map (y :: ·)

def enum : List V → List (List V)
  | [] => [[]]
  | x :: xs => (enum xs).flatMap (insert x)

private theorem insert_eq (x : V) (xs : List V) :
    insert x xs = List.permutations'Aux x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [insert, List.permutations'Aux, ih]

private theorem enum_eq (xs : List V) : enum xs = xs.permutations' := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [enum, List.permutations', ih, show insert x = List.permutations'Aux x from funext (insert_eq x)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert : (enum [0,1,2,3,4,6,7]).all (fun p => !test p) = true := by
  decide +kernel

/-- The test adds one latest vertex against every earlier triple. -/
theorem no_test_order (p : List V) (hp : p.Perm [0,1,2,3,4,6,7]) : test p = false := by
  have hm : p ∈ enum [0,1,2,3,4,6,7] := by rwa [enum_eq,List.mem_permutations']
  simpa using List.all_eq_true.mp cert p hm

theorem nonmetric : cost 0 2 > cost 0 1 + cost 1 2 := by decide +kernel

#print axioms no_test_order
#print axioms nonmetric

def pathCost : V → List V → ℕ
  | u, [] => cost u 0
  | u, v :: vs => cost u v + pathCost v vs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem optimal_cert : (enum [1,2,3,4,5,6,7]).all
    (fun p => decide (50 ≤ pathCost 0 p)) = true := by
  decide +kernel

theorem lower (p : List V) (hp : p.Perm [1,2,3,4,5,6,7]) : 50 ≤ pathCost 0 p := by
  have hm : p ∈ enum [1,2,3,4,5,6,7] := by rwa [enum_eq,List.mem_permutations']
  exact of_decide_eq_true (List.all_eq_true.mp optimal_cert p hm)

theorem costs :
    pathCost 0 [1,2,3,4,5,7,6] = 50 ∧ pathCost 0 [1,2,3,4,5,6,7] = 52 := by
  decide +kernel

#print axioms lower
#print axioms costs

theorem triples_valid (d : V) (l : List V)
    (H : ∀ a b c, [a,b,c].Sublist l → ordered a b c d = true) :
    triples d l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [triples, Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro q hq
      cases q with
      | nil => rfl
      | cons b r =>
        apply List.all_eq_true.mpr
        intro c hc
        have hq' := (List.mem_tails _ _).mp hq
        exact H a b c (((List.singleton_sublist.mpr hc).cons_cons b).trans hq'.sublist |>.cons_cons a)
    · exact ih (fun x y z h => H x y z (h.cons a))

theorem test_valid (p : List V)
    (H : ∀ a b c d, [a,b,c,d].Sublist p.reverse →
      cost a b + cost c d ≤ cost a c + cost b d) :
    test p = true := by
  induction p with
  | nil => rfl
  | cons d l ih =>
    simp only [test,Bool.and_eq_true]
    constructor
    · apply triples_valid
      intro a b c h
      apply decide_eq_true
      apply H
      simpa using h.append (List.Sublist.refl [d])
    · exact ih (fun a b c e h => H a b c e (by
        rw [List.reverse_cons]
        exact h.trans (List.sublist_append_left _ _)))

theorem no_demidenko_reverse_order (p : List V) (hp : p.Perm [0,1,2,3,4,6,7]) :
    ¬ (∀ a b c d, [a,b,c,d].Sublist p.reverse →
      cost a b + cost c d ≤ cost a c + cost b d) := by
  intro H
  exact Bool.noConfusion ((test_valid p H).symm.trans (no_test_order p hp))

#print axioms no_demidenko_reverse_order

theorem no_demidenko_order (p : List V) (hp : p.Perm [0,1,2,3,4,5,6,7]) :
    ¬ (∀ a b c d, [a,b,c,d].Sublist p →
      cost a b + cost c d ≤ cost a c + cost b d) := by
  intro H
  let q := p.erase 5
  have hq : q.Perm [0,1,2,3,4,6,7] := by simpa [q] using hp.erase 5
  have hqr : q.reverse.Perm [0,1,2,3,4,6,7] := (List.reverse_perm q).trans hq
  apply no_demidenko_reverse_order q.reverse hqr
  intro a b c d h
  exact H a b c d ((by simpa using h : [a,b,c,d].Sublist q).trans (List.erase_sublist ..))

#print axioms no_demidenko_order
end BranchingDemidenkoWitness
