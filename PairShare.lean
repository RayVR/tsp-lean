import PairPriority

/-!
# A label for each double rail

At a square, one of three edges belongs to the matching.
The rail multiplicity depends on the membership of one such edge.
-/

namespace RailBridge

variable {V B : Type} [DecidableEq V] [DecidableEq B]
    (a : Equiv.Perm (V × Bool)) (R : Equiv.Perm (B × Bool))
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (t : V × Bool → Bool) (D : Finset B)

def doubleEdge (c : V × Bool → B) (p : V × Bool) : B :=
  if a (a p) = p then
    let z := if (j p).2 then a p else p
    if t z == (j p).2 then c (twin z) else c z
  else (j p).1

omit [DecidableEq V] in
theorem priority_cross (c : V × Bool → B)
    (hj : ∀ p, j (twin p) = twin (j p))
    (hc : ∀ p : V × Bool, (if (j p).1 ∈ D then 1 else 0) +
      (if c p ∈ D then 1 else 0) + (if c (twin p) ∈ D then 1 else 0) = (1 : ℕ))
    (p : V × Bool) :
    if pairMark j D p.1 then decide (c p ∉ D) = true
    else decide (c p ∉ D) ≠ decide (c (twin p) ∉ D) := by
  have h := hc p
  simp [pairMark_eq j D hj]
  split_ifs at h <;> first | omega | simp_all

theorem doubleEdge_spec (c : V × Bool → B)
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hc : ∀ p : V × Bool, (if (j p).1 ∈ D then 1 else 0) +
      (if c p ∈ D then 1 else 0) + (if c (twin p) ∈ D then 1 else 0) = (1 : ℕ))
    (p : V × Bool) :
    pairDouble a j t D (fun x => decide (c x ∉ D)) p =
      decide (doubleEdge a j t c p ∈ D) := by
  by_cases hp : a (a p) = p
  · cases he : (j p).2
    · have h := hc p
      cases ht : t p <;> simp [pairDouble, doubleEdge, hp, ht, he] <;>
        split_ifs at h <;> first | omega | simp_all
    · have h := hc (a p)
      rw [hd p hp, twin_fst] at h
      cases ht : t (a p) <;> simp [pairDouble, doubleEdge, hp, ht, he] <;>
        split_ifs at h <;> first | omega | simp_all
  · simp [pairDouble, doubleEdge, hp]

#print axioms priority_cross
#print axioms doubleEdge_spec

end RailBridge
