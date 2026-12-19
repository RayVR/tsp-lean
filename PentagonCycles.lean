import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Hamiltonian cycles on `K₅` for five tight chains

The table `pentagon` gives the 12 undirected Hamiltonian cycles of `K₅` in one set orientation.
The map `pentagonEdge` gives the port edge table along cycle `k` for a neighbor port map `d`.
Each edge connects two different blocks and gives an even, connected port table for `leg_port_reduction`.
The sum for all 12 cycles is equal to `3` times the full sum of a symmetric matrix with zero diagonal.
For each set of three different vertices `i`, `j`, and `l`, two cycles have `j` and `l` as the neighbors of `i`.
-/

namespace TightChain

open Finset
open scoped BigOperators

/-- Give the 12 undirected Hamiltonian cycles of `K₅` in one set orientation. -/
def pentagon (k : Fin 12) (t : Fin 5) : Fin 5 :=
  (![ ![0, 1, 2, 3, 4],
      ![0, 1, 3, 2, 4],
      ![0, 1, 2, 4, 3],
      ![0, 1, 4, 2, 3],
      ![0, 1, 3, 4, 2],
      ![0, 1, 4, 3, 2],
      ![0, 2, 1, 3, 4],
      ![0, 2, 3, 1, 4],
      ![0, 2, 1, 4, 3],
      ![0, 2, 4, 1, 3],
      ![0, 3, 1, 2, 4],
      ![0, 3, 2, 1, 4] ] : Fin 12 → Fin 5 → Fin 5) k t

/-- Give the port edge table along cycle `k` for a neighbor port map `d`. -/
def pentagonEdge (d : Fin 5 → Fin 5 → Bool) (k : Fin 12) (t : Fin 5) :
    (Fin 5 × Bool) × (Fin 5 × Bool) :=
  ((pentagon k t, d (pentagon k t) (pentagon k (t + 1))),
   (pentagon k (t + 1), d (pentagon k (t + 1)) (pentagon k t)))

/-- Show that cycle `k` is surjective on `Fin 5`. -/
theorem pentagon_surjective (k : Fin 12) : Function.Surjective (pentagon k) := by
  intro i
  revert k i
  decide

/-- Show that cycle `k` is injective on `Fin 5`. -/
theorem pentagon_injective (k : Fin 12) : Function.Injective (pentagon k) := by
  intro t₁ t₂ h
  revert k t₁ t₂ h
  decide

/-- Show that each vertex along cycle `k` is different from the next vertex. -/
theorem pentagon_ne_succ (k : Fin 12) (t : Fin 5) :
    pentagon k t ≠ pentagon k (t + 1) := by
  revert k t
  decide

/-- Show that the two blocks of each port edge in `pentagonEdge` are different. -/
theorem pentagonEdge_blocks_ne (d : Fin 5 → Fin 5 → Bool) (k : Fin 12) (t : Fin 5) :
    (pentagonEdge d k t).1.1 ≠ (pentagonEdge d k t).2.1 :=
  pentagon_ne_succ k t

/-- Show that the two port endpoints of each edge in `pentagonEdge` are different. -/
theorem pentagonEdge_endpoints_ne (d : Fin 5 → Fin 5 → Bool) (k : Fin 12) (t : Fin 5) :
    (pentagonEdge d k t).1 ≠ (pentagonEdge d k t).2 := fun h =>
  pentagon_ne_succ k t (congrArg Prod.fst h)

/-- Show that `pentagonEdge d k` obeys the evenness condition of `leg_port_reduction`. -/
theorem pentagonEdge_even (d : Fin 5 → Fin 5 → Bool) (k : Fin 12) :
    ∀ f : Fin 5 → ZMod 2,
      (∑ t : Fin 5, (f (pentagonEdge d k t).1.1 + f (pentagonEdge d k t).2.1)) = 0 := by
  intro f
  have hshift : (∑ t : Fin 5, f (pentagon k (t + 1))) = ∑ t : Fin 5, f (pentagon k t) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) (fun t => f (pentagon k t))
  simp only [pentagonEdge, Finset.sum_add_distrib, hshift]
  generalize (∑ t : Fin 5, f (pentagon k t)) = s
  fin_cases s <;> decide

/-- Show that `pentagonEdge d k` obeys the connectivity condition of `leg_port_reduction`. -/
theorem pentagonEdge_connected (d : Fin 5 → Fin 5 → Bool) (k : Fin 12) :
    ∀ f : Fin 5 → Bool,
      (∀ t : Fin 5, f (pentagonEdge d k t).1.1 = f (pentagonEdge d k t).2.1) →
      ∀ i j : Fin 5, f i = f j := by
  intro f hf i j
  dsimp only [pentagonEdge] at hf
  have hstep : ∀ n : ℕ, f (pentagon k (n : Fin 5)) = f (pentagon k 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : Fin 5) = (n : Fin 5) + 1 := by simp
      rw [hcast, ← hf (n : Fin 5), ih]
  have hall : ∀ t : Fin 5, f (pentagon k t) = f (pentagon k 0) := by
    intro t
    have ht := hstep t.val
    simpa using ht
  obtain ⟨ti, hti⟩ := pentagon_surjective k i
  obtain ⟨tj, htj⟩ := pentagon_surjective k j
  rw [← hti, ← htj, hall ti, hall tj]

private lemma pentagon_edge_count (i j : Fin 5) (hij : i ≠ j) :
    (∑ k : Fin 12, ∑ t : Fin 5,
      if (pentagon k t = i ∧ pentagon k (t + 1) = j) ∨
         (pentagon k t = j ∧ pentagon k (t + 1) = i)
      then (1 : ℕ) else 0) = 6 := by
  revert i j hij
  decide

private lemma symm_cost_expand (C : Fin 5 → Fin 5 → ℝ) (hs : ∀ i j, C i j = C j i)
    {a b : Fin 5} (hab : a ≠ b) :
    C a b = ∑ i : Fin 5, ∑ j : Fin 5,
      if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then C i j / 2 else 0 := by
  have hinner (i : Fin 5) :
      (∑ j : Fin 5, if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then C i j / 2 else 0) =
        (if a = i then C a b / 2 else 0) + (if b = i then C b a / 2 else 0) := by
    by_cases hai : a = i
    · subst hai
      have hba : ¬ b = a := Ne.symm hab
      simp [hba]
    · by_cases hbi : b = i
      · subst hbi
        simp [hai]
      · simp [hai, hbi]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  simp [hs a b]

/-- Give the weighted edge sum for all 12 cycles for a symmetric matrix `C` with zero diagonal. -/
theorem pentagon_sum (C : Fin 5 → Fin 5 → ℝ) (hs : ∀ i j, C i j = C j i) (h0 : ∀ i, C i i = 0) :
    ∑ k : Fin 12, ∑ t : Fin 5, C (pentagon k t) (pentagon k (t + 1)) =
      3 * ∑ i : Fin 5, ∑ j : Fin 5, C i j := by
  have hexp :
      (∑ k : Fin 12, ∑ t : Fin 5, C (pentagon k t) (pentagon k (t + 1))) =
        ∑ k : Fin 12, ∑ t : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
          if (pentagon k t = i ∧ pentagon k (t + 1) = j) ∨
             (pentagon k t = j ∧ pentagon k (t + 1) = i)
          then C i j / 2 else 0 :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
      symm_cost_expand C hs (pentagon_ne_succ k t)
  rw [hexp]
  have hswap1 :
      (∑ k : Fin 12, ∑ t : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
          if (pentagon k t = i ∧ pentagon k (t + 1) = j) ∨
             (pentagon k t = j ∧ pentagon k (t + 1) = i)
          then C i j / 2 else 0) =
        ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 12, ∑ t : Fin 5,
          if (pentagon k t = i ∧ pentagon k (t + 1) = j) ∨
             (pentagon k t = j ∧ pentagon k (t + 1) = i)
          then C i j / 2 else 0 := by
    calc
      _ = ∑ k : Fin 12, ∑ i : Fin 5, ∑ t : Fin 5, ∑ j : Fin 5,
            if (pentagon k t = i ∧ pentagon k (t + 1) = j) ∨
               (pentagon k t = j ∧ pentagon k (t + 1) = i)
            then C i j / 2 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 5, ∑ k : Fin 12, ∑ t : Fin 5, ∑ j : Fin 5,
            if (pentagon k t = i ∧ pentagon k (t + 1) = j) ∨
               (pentagon k t = j ∧ pentagon k (t + 1) = i)
            then C i j / 2 else 0 := Finset.sum_comm
      _ = ∑ i : Fin 5, ∑ k : Fin 12, ∑ j : Fin 5, ∑ t : Fin 5,
            if (pentagon k t = i ∧ pentagon k (t + 1) = j) ∨
               (pentagon k t = j ∧ pentagon k (t + 1) = i)
            then C i j / 2 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 12, ∑ t : Fin 5,
            if (pentagon k t = i ∧ pentagon k (t + 1) = j) ∨
               (pentagon k t = j ∧ pentagon k (t + 1) = i)
            then C i j / 2 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp [h0 i]
  · have hcount_real :
        (∑ k : Fin 12, ∑ t : Fin 5,
            if (pentagon k t = i ∧ pentagon k (t + 1) = j) ∨
               (pentagon k t = j ∧ pentagon k (t + 1) = i)
            then C i j / 2 else 0) =
          ((∑ k : Fin 12, ∑ t : Fin 5,
              if (pentagon k t = i ∧ pentagon k (t + 1) = j) ∨
                 (pentagon k t = j ∧ pentagon k (t + 1) = i)
              then (1 : ℕ) else 0 : ℕ) : ℝ) * (C i j / 2) := by
      push_cast
      simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [hcount_real, pentagon_edge_count i j hij]
    norm_num
    ring

/-- Count the cycles in which two different vertices `j` and `l` are the neighbors of `i`. -/
theorem pentagon_pair_count (i j l : Fin 5) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (Finset.univ.filter (fun k : Fin 12 =>
      ∀ t : Fin 5,
        (pentagon k t = i → pentagon k (t+1) = j ∨ pentagon k (t+1) = l) ∧
        (pentagon k (t+1) = i → pentagon k t = j ∨ pentagon k t = l))).card = 2 := by
  revert i j l hij hil hjl
  decide

#print axioms pentagon_ne_succ
#print axioms pentagonEdge_blocks_ne
#print axioms pentagonEdge_endpoints_ne
#print axioms pentagonEdge_even
#print axioms pentagonEdge_connected
#print axioms pentagon_sum
#print axioms pentagon_pair_count

end TightChain
