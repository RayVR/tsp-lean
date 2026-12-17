import AtomicParity
import CutObjectives

namespace OddMatching

open Finset FractionalCuts CutObjectives

noncomputable section

/-- Odd cuts and vertex potentials give an atomic matching price bound. -/
theorem Atom.price {W I : Type} [Fintype W] [DecidableEq W] [Fintype I]
    {x : W → W → ℝ} (hx : Atom x) (c : W → W → ℝ) (p : W → ℝ)
    (S : I → Finset W) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hodd : ∀ i, Odd (S i).card)
    (hbound : ∀ u v, u ≠ v →
      p u + p v + (∑ i, w i * delta (S i) u v) ≤ c u v) :
    2 * (∑ v, p v) + 2 * (∑ i, w i) ≤ objective c x := by
  have hcut (i : I) : 2 ≤ cutWeight x (S i) := (hx.point).odd (S i) (hodd i)
  have hcuts : 2 * (∑ i, w i) ≤
      objective (fun u v => ∑ i, w i * delta (S i) u v) x := by
    calc
      2 * (∑ i, w i) = ∑ i, 2 * w i := by rw [Finset.mul_sum]
      _ ≤ ∑ i, w i * cutWeight x (S i) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [mul_nonneg (hw i) (sub_nonneg.mpr (hcut i))]
      _ = objective (fun u v => ∑ i, w i * delta (S i) u v) x := by
        calc
          (∑ i, w i * cutWeight x (S i)) =
              ∑ i, objective (fun u v => w i * delta (S i) u v) x := by
            apply Finset.sum_congr rfl
            intro i _
            rw [objective_mul, objective_delta hx.symm]
          _ = _ := by
            symm
            simpa using objective_sum x (Finset.univ : Finset I)
              (fun i u v => w i * delta (S i) u v)
  have hpoint (u v : W) :
      (p u + p v + ∑ i, w i * delta (S i) u v) * x u v ≤ c u v * x u v := by
    by_cases huv : u = v
    · subst v
      simp [hx.diag]
    · exact mul_le_mul_of_nonneg_right (hbound u v huv) (hx.nonneg u v)
  have hobjective : objective
      (fun u v => p u + p v + ∑ i, w i * delta (S i) u v) x ≤ objective c x := by
    unfold objective
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    exact hpoint u v
  rw [show (fun u v => p u + p v + ∑ i, w i * delta (S i) u v) =
      fun u v => (p u + p v) + (∑ i, w i * delta (S i) u v) by rfl,
    objective_add, objective_potential hx.symm hx.row p] at hobjective
  linarith

/-- Two marked edges give an atomic matching price bound. -/
theorem Atom.marker_price {W I : Type} [Fintype W] [DecidableEq W] [Fintype I]
    {x : W → W → ℝ} (hx : Atom x) (c : W → W → ℝ) (p : W → ℝ)
    (S : I → Finset W) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hodd : ∀ i, Odd (S i).card) (a b d e : W) (r t : ℝ)
    (hbound : ∀ u v, u ≠ v →
      p u + p v + (∑ i, w i * delta (S i) u v) ≤
        c u v + r * edgeInd a b u v + t * edgeInd d e u v) :
    2 * (∑ v, p v) + 2 * (∑ i, w i) ≤
      objective c x + r * x a b + t * x d e := by
  have hprice := hx.price
    (fun u v => c u v + r * edgeInd a b u v + t * edgeInd d e u v)
    p S w hw hodd hbound
  rw [show (fun u v => c u v + r * edgeInd a b u v + t * edgeInd d e u v) =
      fun u v => c u v + (r * edgeInd a b u v + t * edgeInd d e u v) by
        funext u v
        ring,
    objective_add, objective_add, objective_mul, objective_mul,
    objective_edge_value hx.symm a b, objective_edge_value hx.symm d e] at hprice
  linarith

#print axioms Atom.price
#print axioms Atom.marker_price

end
end OddMatching
