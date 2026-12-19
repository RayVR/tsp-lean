import PairBits

/-!
# One choice of cross edges for each matching

At each square, give priority to the triangle end if one exists.
The three edges at that compressed vertex specify the matching
status and the two cross edges.
-/

namespace RailBridge

variable {V B : Type} [DecidableEq V] [DecidableEq B]
    (a : Equiv.Perm (V × Bool)) (R : Equiv.Perm (B × Bool))
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (t : V × Bool → Bool) (D : Finset B)

def priorityEnd (p : V × Bool) : Bool :=
  decide (a (a p) ≠ p) || (decide (a (a (twin p)) = twin p) && p.2)

def priorityEdge (p : V × Bool) : B :=
  let s := priorityEnd a p
  let z := if s then p else twin p
  (sidePort R (fun _ => t z) (j z) (!s)).1.1

omit [DecidableEq B] in
theorem priority_twin
    (hsep : ∀ p, a (a p) = p ∨ a (a (twin p)) = twin p)
    (p : V × Bool) : priorityEnd a (twin p) = !priorityEnd a p := by
  rcases hsep p with h | h
  · by_cases h' : a (a (twin p)) = twin p <;> simp [priorityEnd, h, h', twin]
  · by_cases h' : a (a p) = p <;> simp [priorityEnd, h, h', twin]
    exact h

theorem priority_count
    (hj : ∀ p, j (twin p) = twin (j p))
    (hsep : ∀ p, a (a p) = p ∨ a (a (twin p)) = twin p)
    (hD : ∀ p : B × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (p : V × Bool) :
    (if (j p).1 ∈ D then 1 else 0) +
      (if priorityEdge a R j t p ∈ D then 1 else 0) +
      (if priorityEdge a R j t (twin p) ∈ D then 1 else 0) = (1 : ℕ) := by
  have h := hD (j p)
  have h' := hD (twin (j p))
  rw [twin_fst] at h'
  cases he : priorityEnd a p
  · cases ht : t (twin p) <;> simp [priorityEdge, priority_twin a hsep p, he, sidePort, ht, hj] <;> omega
  · cases ht : t p <;> simp [priorityEdge, priority_twin a hsep p, he, sidePort, ht, hj] <;> omega

theorem priority_row
    (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p)
    (ha : ∀ p, a (i p) = i (R p))
    (hD : ∀ p : B × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (z : B × Bool) (hz : z.1 ∉ D) :
    pairRow a j t D (fun p => decide (priorityEdge a R j t p ∉ D)) (i z) = true := by
  rw [pairRow_end a R j i t D _ hi hji ha]
  have h := hD z
  simp only [if_neg hz] at h
  cases ht : t (i z) <;>
    simp [innerBit, rightDouble, priorityEdge, priorityEnd, hi, hji, sidePort, ht, hz] <;>
    split_ifs at h <;> first | omega | simp_all

#print axioms priority_count
#print axioms priority_row

end RailBridge
