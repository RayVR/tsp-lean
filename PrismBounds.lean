import PrismHierarchy
import SquaresImplySA
import MatrixTour

/-!
A single matrix gives the exact tour and the linear lower bounds for two hierarchies.
The machine receives only the matrix. The output gives city names in pairs.
-/

namespace PrismBounds
open Finset StandardSA TSPRealTours PrismScan MatrixTour

/-- A matrix of small integers with no column labels in its entries. -/
def matrix {n p : ℕ} (e : Fin n ≃ Fin p × Bool) (u v : Fin n) : ℕ :=
  (if (e u).2 = (e v).2 then 0 else 1) + 3 * (if (e u).1 = (e v).1 then 0 else 1)

theorem charge {n p : ℕ} (e : Fin n ≃ Fin p × Bool) (u v : Fin n) :
    (matrix e u v : ℝ) = CombGap.cost (e u) (e v) := by
  simp [matrix,CombGap.cost,apply_ite Nat.cast]

/-- All orders have an instance, with no restriction on the choice of city names. -/
theorem sizes (d : ℕ) :
    Nonempty (Fin (48*d+54) ≃ Fin (2*(12*d+13)+1) × Bool) :=
  ⟨Fintype.equivOfCardEq (by simp; omega)⟩

/-- A fixed program finds a minimum tour from a permuted cost matrix.
At the same time the standard linear and semidefinite relaxations have a gap of one. -/
theorem simultaneous (d : ℕ) (hd : 1 ≤ d)
    (e : Fin (48*d+54) ≃ Fin (2*(12*d+13)+1) × Bool) :
    let n := 48*d+54
    let k := 12*d+13
    let b := 4 * ((2*k+1 : ℕ) : ℝ)
    let c := fun u v => (matrix e u v : ℝ)
    let data := input (matrix e) (List.finRange n)
    n = 48*(d+1)+6 ∧ n = 4*(k-1)+6 ∧
    (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 0 < c u v) ∧
    (∀ u v, c u v = c v u) ∧ (∀ u v w, c u w ≤ c u v + c v w) ∧
    (∀ u v, decodeCharge (bits (matrix e u v)) = some (matrix e u v)) ∧
    data.length = 3*n^2 ∧
    (∃ a l, PrismRows.solve (matrix e) = some (a,l) ∧
      tick^[2*n^2+n+2] (some (Turing.TM2.init 0 data)) = some (terminal (tourCode (a :: l))) ∧
      tick (some (terminal (tourCode (a :: l)))) = none ∧
      IsTour a l ∧ pathCost c a l a = b+1 ∧
      ∀ a' l', IsTour a' l' → pathCost c a l a ≤ pathCost c a' l' a') ∧
    (∀ t (P : (Fin n → Fin n → ℝ) → Prop),
      (∃ y, Feasible t y ∧ P (projection y)) ↔
        ∃ m, LiftedSubtour.Signed t m ∧ P (fun u v => m {(u,v)})) ∧
    (∀ t, (∀ y, Feasible t y → b ≤ objective c (projection y)) ∧
      ((∃ y, Feasible t y ∧ objective c (projection y) = b) ↔ t < k)) ∧
    (∀ r, 1 ≤ r → r ≤ d+1 →
      (∀ y, StandardSOS.Feasible r y → b ≤ objective c (projection y)) ∧
      (∃ y, StandardSOS.Feasible r y ∧ objective c (projection y) = b)) := by
  intro n k b c data
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hc (u v : Fin n) : c u v = CombGap.cost (e u) (e v) := charge e u v
  have hz (u v : Fin n) (_ : u ≠ v) :
      c u v = CombGap.cost (e u) (e v) + (0 : ℝ) + 0 := by simp [hc]
  have hsa (t : ℕ) :
      (∀ y, Feasible t y → b ≤ objective c (projection y)) ∧
      ((∃ y, Feasible t y ∧ objective c (projection y) = b) ↔ t < k) := by
    simpa only [sum_const_zero,mul_zero,add_zero] using
      PrismHierarchy.sa_threshold hk e (fun _ => 0) c hz t
  obtain ⟨hrun,hstop,hdata,a,l,hsol,hlist,ht,hcst,hbest⟩ :=
    machine_correct (matrix e) hk e (charge e)
  rw [hlist] at hrun hstop
  refine ⟨by dsimp [n]; omega,by dsimp [n,k]; omega,?_,?_,?_,?_,?_,hdata,
    ⟨a,l,hsol,hrun,hstop,ht,?_,hbest⟩,
    ?_,hsa,?_⟩
  · intro u
    simp [hc,CombGap.cost]
  · intro u v h
    have hne : matrix e u v ≠ 0 := fun he => h ((PrismRows.zero_iff_eq _ e (charge e) u v).mp he).symm
    dsimp only [c]
    exact_mod_cast Nat.pos_of_ne_zero hne
  · intro u v
    rw [hc,hc,CombGap.symm]
  · intro u v w
    rw [hc,hc,hc]
    exact CombGap.triangle _ _ _
  · intro u v
    apply decodeCharge_bits
    unfold matrix
    split_ifs <;> norm_num
  · simpa only [b,c,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hcst
  · intro t P
    have he : instDecidableEqFin n = (LinearOrder.toDecidableEq : DecidableEq (Fin n)) :=
      Subsingleton.elim _ _
    rw [he]
    exact SAEquivalence.exists_feasible_iff_exists_signed P
  · intro r hr hrd
    constructor
    · intro y hy
      obtain ⟨z,hz',hp⟩ := StandardSOS.exists_sa hr hy
      rw [← hp]
      exact (hsa _).1 z hz'
    · have hq : 2*k+1 = (2*(4*(d+1))+1)*3 := by dsimp [k]; omega
      simpa only [sum_const_zero,mul_zero,add_zero] using
        PrismHierarchy.squares hd hr hrd (by omega) hq e (fun _ => 0) c hz

#print axioms sizes
#print axioms simultaneous

end PrismBounds
