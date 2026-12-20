import JointFee
import GraphBoundary

/-!
# Partition bounds from vertex weights

Each state has vertex weights and a root vertex.
Each non-root class gives a cut of weight one or more.
The sum of these cuts gives the partition bound from the edge budgets.
-/

namespace RailBridge

open Finset

/-- Cut bounds from vertex weights at a root vertex give `PartitionBounds`. -/
theorem incidence_rank {V E Ω : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    [DecidableEq E] [Fintype Ω] (d : E → V × V) (S : Ω → Finset E)
    (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (w : Ω → V → ℝ) (hw : ∀ i v, 0 ≤ w i v)
    (b : E → ℝ) (hbudget : ∀ e, (∑ i, p i *
      (if e ∈ S i then 0 else w i (d e).1 + w i (d e).2)) ≤ b e)
    (hcut : ∀ i, ∃ r : V, ∀ f : V → Bool, f r = false → PathSubtour.Nonconstant f →
      (∀ e ∈ S i, f (d e).1 = f (d e).2) →
      1 ≤ ∑ e, ((if f (d e).1 = true ∧ f (d e).2 = false then w i (d e).1 else 0) +
        (if f (d e).2 = true ∧ f (d e).1 = false then w i (d e).2 else 0))) :
    PartitionBounds (fun _ => d) S p b := by
  intro P g hg
  have hstate (i : Ω) :
      (((univ.image (g i)).card - 1 : ℕ) : ℝ) ≤
        ∑ e ∈ P, (if e ∈ S i then 0 else w i (d e).1 + w i (d e).2) := by
    obtain ⟨r, hr⟩ := hcut i
    let Q : Finset V := (univ.image (g i)).erase (g i r)
    have hQcard : Q.card = (univ.image (g i)).card - 1 :=
      card_erase_of_mem (mem_image_of_mem (g i) (mem_univ r))
    have hclass (q : V) (hq : q ∈ Q) :
        1 ≤ ∑ e : E,
          ((if g i (d e).1 = q ∧ g i (d e).2 ≠ q then w i (d e).1 else 0) +
            (if g i (d e).2 = q ∧ g i (d e).1 ≠ q then w i (d e).2 else 0)) := by
      have hne : q ≠ g i r := (mem_erase.mp hq).1
      have hmem : q ∈ univ.image (g i) := (mem_erase.mp hq).2
      obtain ⟨v, _, hv⟩ := mem_image.mp hmem
      let f : V → Bool := fun u => decide (g i u = q)
      have hfr : f r = false := by
        simp [f, hne.symm]
      have hnc : PathSubtour.Nonconstant f := by
        refine ⟨v, r, ?_⟩
        simp [f, hv, hne.symm]
      have hS : ∀ e ∈ S i, f (d e).1 = f (d e).2 := by
        intro e he
        exact congrArg (fun x => decide (x = q)) (hg i e (Or.inl he))
      simpa [f] using hr f hfr hnc hS
    have hedge (e : E) :
        (∑ q ∈ Q,
          ((if g i (d e).1 = q ∧ g i (d e).2 ≠ q then w i (d e).1 else 0) +
            (if g i (d e).2 = q ∧ g i (d e).1 ≠ q then w i (d e).2 else 0))) ≤
          if e ∈ P then (if e ∈ S i then 0 else w i (d e).1 + w i (d e).2) else 0 := by
      by_cases he : e ∈ S i ∨ e ∉ P
      · have hde : g i (d e).1 = g i (d e).2 := hg i e he
        have hzero :
            (∑ q ∈ Q,
              ((if g i (d e).1 = q ∧ g i (d e).2 ≠ q then w i (d e).1 else 0) +
                (if g i (d e).2 = q ∧ g i (d e).1 ≠ q then w i (d e).2 else 0))) = 0 := by
          refine sum_eq_zero fun q _ => ?_
          simp [hde]
        rw [hzero]
        rcases he with heS | heP
        · simp [heS]
        · simp [heP]
      · push_neg at he
        rcases he with ⟨heS, heP⟩
        rw [if_pos heP, if_neg heS, sum_add_distrib]
        have hterm (u v : V) :
            (∑ q ∈ Q, if g i u = q ∧ g i v ≠ q then w i u else 0) ≤ w i u := by
          calc
            (∑ q ∈ Q, if g i u = q ∧ g i v ≠ q then w i u else 0)
                ≤ ∑ q ∈ Q, if q = g i u then w i u else 0 := by
                  refine sum_le_sum fun q _ => ?_
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact (h2 h1.1.symm).elim
                  · exact hw i u
                  · exact le_rfl
            _ = if g i u ∈ Q then w i u else 0 := by
                  rw [sum_ite_eq']
            _ ≤ w i u := by
                  split_ifs
                  · exact le_rfl
                  · exact hw i u
        exact add_le_add (hterm (d e).1 (d e).2) (hterm (d e).2 (d e).1)
    calc
      (((univ.image (g i)).card - 1 : ℕ) : ℝ)
          = (Q.card : ℝ) := by rw [hQcard]
      _ = ∑ _q ∈ Q, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ Q, ∑ e : E,
            ((if g i (d e).1 = q ∧ g i (d e).2 ≠ q then w i (d e).1 else 0) +
              (if g i (d e).2 = q ∧ g i (d e).1 ≠ q then w i (d e).2 else 0)) :=
            sum_le_sum hclass
      _ = ∑ e : E, ∑ q ∈ Q,
            ((if g i (d e).1 = q ∧ g i (d e).2 ≠ q then w i (d e).1 else 0) +
              (if g i (d e).2 = q ∧ g i (d e).1 ≠ q then w i (d e).2 else 0)) :=
            sum_comm
      _ ≤ ∑ e : E,
            if e ∈ P then (if e ∈ S i then 0 else w i (d e).1 + w i (d e).2) else 0 :=
            sum_le_sum fun e _ => hedge e
      _ = ∑ e ∈ P, (if e ∈ S i then 0 else w i (d e).1 + w i (d e).2) := by
            rw [← sum_filter]
            simp
  calc
    (∑ i, p i * (((univ.image (g i)).card - 1 : ℕ) : ℝ))
        ≤ ∑ i, p i * ∑ e ∈ P, (if e ∈ S i then 0 else w i (d e).1 + w i (d e).2) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstate i) (hp i)
    _ = ∑ i, ∑ e ∈ P, p i * (if e ∈ S i then 0 else w i (d e).1 + w i (d e).2) := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
    _ = ∑ e ∈ P, ∑ i, p i * (if e ∈ S i then 0 else w i (d e).1 + w i (d e).2) :=
          sum_comm
    _ ≤ ∑ e ∈ P, b e :=
          sum_le_sum fun e _ => hbudget e

#print axioms incidence_rank

end RailBridge
