import CycleWindow
import HeavyForest
import CycleSquare
import IndecomposableTriples

/-!
# Exact tour counts for consecutive triples

Each circular order contributes a feasible integer tensor and three tours.
The orders in a sum need not agree.
-/

namespace FractionalCuts
open Finset TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The union of two feasible systems has the sum of their denominators. -/
theorem TripleCounts.add {p q : ℕ} {a m : V → V → V → ℕ}
    (ha : TripleCounts p a) (hm : TripleCounts q m) : TripleCounts (p+q) (a+m) where
  positive := Nat.add_pos_left ha.positive _
  arms i j k := congrArg₂ (· + ·) (ha.arms i j k) (hm.arms i j k)
  centers i j k := congrArg₂ (· + ·) (ha.centers i j k) (hm.centers i j k)
  diag i j := by simp [ha.diag,hm.diag]
  degree i := by simp [sum_add_distrib,ha.degree i,hm.degree i,Nat.mul_add]
  sparse A hc hp := by
    simp only [Pi.add_apply,sum_add_distrib,mul_add,add_mul]
    exact Nat.add_le_add (ha.sparse A hc hp) (hm.sparse A hc hp)

/-- The specified edges of the consecutive triples split into three tours. -/
theorem cycle_windows_packed (hn : 3 ≤ Fintype.card V) (r : V)
    (P : Equiv.Perm V) (hP : P.IsCycleOn Set.univ) :
    Packed r 1 (cycleWindowMultiplicity P) := by
  obtain ⟨C,hC,hcount⟩ := cycleSquare_packing hn hP
  exact packed_iff_cycles.mpr ⟨C,hC,fun i j =>
    (hcount i j).trans (cycleWindow_edge_count P i j).symm⟩

/-- The sum gives one feasible tensor and three tours for each circular order. -/
theorem sum_cycle_windows (hn : 3 ≤ Fintype.card V) (r : V) {q : ℕ}
    (hq : 0 < q) (P : Fin q → Equiv.Perm V) (hP : ∀ i, (P i).IsCycleOn Set.univ) :
    let m := ∑ i, cycleWindowMultiplicity (P i)
    TripleCounts q m ∧ Packed r q m := by
  induction q with
  | zero => omega
  | succ q ih =>
    intro m
    have hc := cycleWindow_counts hn (P 0) (hP 0)
    have hp := cycle_windows_packed hn r (P 0) (hP 0)
    cases q with
    | zero => simpa [m] using And.intro hc hp
    | succ q =>
      obtain ⟨ha,hb⟩ := ih (by omega) (fun i => P i.succ) (fun i => hP i.succ)
      unfold m
      rw [Fin.sum_univ_succ,add_comm (cycleWindowMultiplicity (P 0))]
      exact ⟨ha.add hc,hb.add hp⟩

/-- The saturated cycle gives a unique integer system at each denominator. -/
theorem TripleCounts.packed_of_heavy_cycle {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (hn : 4 ≤ Fintype.card V) (r : V)
    (P : Equiv.Perm V) (hP : P.IsCycleOn Set.univ)
    (he : ∀ v, used (fun i j l => (m i j l : ℝ) / (3 * q)) v (P v) = 2/3) :
    m = (fun i j l => q * cycleWindowMultiplicity P i j l) ∧ Packed r q m := by
  have heq := forced_cycle_windows hm.weights hn P hP he
  have hm' : m = (fun i j l => q * cycleWindowMultiplicity P i j l) := by
    funext i j l
    have h := congrFun (congrFun (congrFun heq i) j) l
    have hq := hm.positive
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul]
    change (m i j l : ℝ) / (3 * q) = (cycleWindowMultiplicity P i j l : ℝ) / 3 at h
    field_simp at h
    linarith
  refine ⟨hm',?_⟩
  rw [hm']
  simpa using (cycle_windows_packed (by omega) r P hP).multiply q

open scoped Classical

/-- The count of heavy edges gives one order on all cities. -/
theorem TripleWeights.forced_order {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 5 ≤ Fintype.card V)
    (he : Fintype.card V - 1 ≤ #(heavyGraph U).edgeFinset) :
    ∃ P : Equiv.Perm V, P.IsCycleOn Set.univ ∧
      ∀ v, used U v (P v) = 2/3 := by
  obtain ⟨P,hP,a,h⟩ := exists_cycle_except_of_sparse_graph (heavyGraph U) hn
    (hu.heavy_sparse hn) (hu.heavy_degree hn) he
  exact ⟨P,hP,heavy_cycle_completion hu (by omega) P hP a (fun v hv => (h v hv).2.1)⟩

/-- The edge count gives an exact decomposition at each denominator. -/
theorem TripleWeights.packed_of_heavy_count {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 5 ≤ Fintype.card V) (r : V)
    (he : Fintype.card V - 1 ≤ #(heavyGraph U).edgeFinset)
    {q : ℕ} {m : V → V → V → ℕ} (hq : 0 < q)
    (hm : ∀ i j l, 3 * (q:ℝ) * U i j l = m i j l) :
    Packed r q m := by
  obtain ⟨P,hP,h⟩ := hu.forced_order hn he
  apply ((hu.counts hq hm).packed_of_heavy_cycle (by omega) r P hP ?_).2
  have hw : (fun i j l => (m i j l : ℝ) / (3 * q)) = U := by
    funext i j l
    rw [← hm]
    field_simp
  rw [hw]
  exact h

#print axioms TripleWeights.forced_order
#print axioms TripleWeights.packed_of_heavy_count
#print axioms cycle_windows_packed
#print axioms sum_cycle_windows
#print axioms TripleCounts.packed_of_heavy_cycle

end
end FractionalCuts
