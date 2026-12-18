import JoinExpandedGraph

/-!
# A path as a region with four ports

Each path has two ports at each end. A single copy has odd degree at its ends.
The graph for the subtour point has two copies of each step.
A path of length zero gives four ports at one city.
-/

namespace RailBridge.Join

open Finset

noncomputable section

def pathStep (L : ℕ) : Fin L → Fin (L + 1) × Fin (L + 1) :=
  fun i ↦ (i.castSucc, i.succ)

def pathTip (L : ℕ) (b : Bool) : Fin (L + 1) := if b then Fin.last L else 0

private theorem path_incidence {M : Type} [AddCommMonoid M] (L : ℕ)
    (q : Fin (L + 1) → M) :
    (∑ i : Fin L, (q i.castSucc + q i.succ)) + q 0 + q (Fin.last L) =
      (∑ x, q x) + ∑ x, q x := by
  rw [sum_add_distrib]
  have hleft := Fin.sum_univ_castSucc q
  have hright := Fin.sum_univ_succ q
  calc
    (∑ i : Fin L, q i.castSucc) + (∑ i : Fin L, q i.succ) + q 0 + q (Fin.last L) =
        ((∑ i : Fin L, q i.castSucc) + q (Fin.last L)) +
          (q 0 + ∑ i : Fin L, q i.succ) := by abel
    _ = (∑ x, q x) + ∑ x, q x := by rw [← hleft, ← hright]

theorem path_connected (L : ℕ) : Connected (pathStep L) univ := by
  intro f hf
  have h (i : Fin (L + 1)) : f i = f 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hf i (mem_univ _)).symm.trans ih
  exact fun i j => (h i).trans (h j).symm

theorem path_parity (L : ℕ) (f : Fin (L + 1) → ZMod 2) :
    (∑ i, (f (pathStep L i).1 + f (pathStep L i).2)) =
      f (pathTip L false) + f (pathTip L true) := by
  have h := path_incidence L f
  rw [zmod_two_double, add_assoc, ← eq_neg_iff_add_eq_zero, CharTwo.neg_eq] at h
  exact h

def pathPorts (L : ℕ) : Fin 4 → Fin (L + 1) :=
  ![0, 0, Fin.last L, Fin.last L]

def pathEdges (L : ℕ) : Bool × Fin L → Fin (L + 1) × Fin (L + 1) :=
  fun e ↦ pathStep L e.2

theorem pathEdges_loopless (L : ℕ) :
    ∀ e, (pathEdges L e).1 ≠ (pathEdges L e).2 := by
  rintro ⟨b, i⟩ h
  have hv := congrArg Fin.val h
  simp [pathEdges, pathStep] at hv

theorem path_region_degree (L : ℕ) (q : Fin (L + 1) → ℕ) :
    (∑ e, (q (pathEdges L e).1 + q (pathEdges L e).2)) +
        ∑ p, q (pathPorts L p) = 4 * ∑ x, q x := by
  have h := path_incidence L q
  have hedge : (∑ e, (q (pathEdges L e).1 + q (pathEdges L e).2)) =
      2 * ∑ i, (q (pathStep L i).1 + q (pathStep L i).2) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, pathEdges, two_mul]
  have hp : (∑ p, q (pathPorts L p)) = 2 * q 0 + 2 * q (Fin.last L) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp [pathPorts]
    omega
  rw [hedge, hp]
  simp only [pathStep] at h ⊢
  omega

private theorem path_boundary_pos (L : ℕ) (s : Fin (L + 1) → Bool)
    (hs : PathSubtour.Nonconstant s) : 0 < boundary (pathStep L) s := by
  classical
  apply Nat.pos_of_ne_zero
  intro hz
  have hedge (i : Fin L) : s i.castSucc = s i.succ := by
    have hle : jump (s i.castSucc) (s i.succ) ≤ boundary (pathStep L) s := by
      unfold boundary
      exact single_le_sum (s := univ)
        (f := fun e : Fin L ↦ jump (s (pathStep L e).1) (s (pathStep L e).2))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have hj : jump (s i.castSucc) (s i.succ) = 0 := by omega
    by_cases heq : s i.castSucc = s i.succ
    · exact heq
    · simp [jump, heq] at hj
  obtain ⟨u, v, huv⟩ := hs
  exact huv (path_connected L s (fun i _ => hedge i) u v)

private theorem jump_cast (x y : Bool) :
    ((jump x y : ℕ) : ZMod 2) =
      (if x then 1 else 0) + if y then 1 else 0 := by
  cases x <;> cases y <;> decide

theorem path_region_cut (L : ℕ)
    (s : Fin (L + 1) → Bool) (hs : PathSubtour.Nonconstant s) (y : Bool) :
    4 ≤ boundary (pathEdges L) s + ∑ p, jump (s (pathPorts L p)) y := by
  let q : Fin (L + 1) → ZMod 2 := fun x ↦ if s x then 1 else 0
  let N := boundary (pathStep L) s + jump (s 0) y + jump (s (Fin.last L)) y
  have hNpos : 0 < N := by
    have hp := path_boundary_pos L s hs
    omega
  have hNcast : (N : ZMod 2) = 0 := by
    have hi := path_incidence L q
    have hy : (if y then (1 : ZMod 2) else 0) + (if y then 1 else 0) = 0 :=
      zmod_two_double _
    unfold N boundary
    push_cast
    simp_rw [jump_cast]
    change (∑ i : Fin L, (q i.castSucc + q i.succ)) +
      (q 0 + (if y then 1 else 0)) +
      (q (Fin.last L) + (if y then 1 else 0)) = 0
    calc
      _ = ((∑ i : Fin L, (q i.castSucc + q i.succ)) + q 0 + q (Fin.last L)) +
          ((if y then 1 else 0) + if y then 1 else 0) := by ac_rfl
      _ = ((∑ x, q x) + ∑ x, q x) +
          ((if y then 1 else 0) + if y then 1 else 0) := by rw [hi]
      _ = 0 := by rw [zmod_two_double, hy, zero_add]
  have hNeven : Even N :=
    even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd N 2).mp hNcast)
  have hN : 2 ≤ N := by
    obtain ⟨m, hm⟩ := hNeven
    omega
  have hedge : boundary (pathEdges L) s = 2 * boundary (pathStep L) s := by
    unfold boundary
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [pathEdges, two_mul]
  have hport : (∑ p, jump (s (pathPorts L p)) y) =
      2 * jump (s 0) y + 2 * jump (s (Fin.last L)) y := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp [pathPorts]
    omega
  rw [hedge, hport]
  omega

#print axioms path_connected
#print axioms path_parity
#print axioms path_region_degree
#print axioms path_region_cut

end
end RailBridge.Join
