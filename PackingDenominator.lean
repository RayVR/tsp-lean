import TripleCaratheodory
import IndecomposableTriples

/-!
# Denominators for exact tour decompositions

An integer tensor of large scale contains one full extreme summand.
Subtract the summand from the convex combination and normalize what remains.
The residual counts satisfy each integer constraint.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A large denominator forces an additive decomposition. -/
theorem IndecomposableTriples.denominator_le {q : ℕ} {m : V → V → V → ℕ}
    (hm : IndecomposableTriples q m) : q ≤ (Fintype.card V ^ 3 + 1).factorial := by
  classical
  by_contra! hq
  let d := Fintype.card V ^ 3
  let N := d.factorial
  have hbound : (d+1)*N < q := by rwa [← Nat.factorial_succ]
  let U := fun i j l => (m i j l : ℝ) / (3 * q)
  have hu : TripleWeights U := hm.1.weights
  have hpos := hm.1.positive
  obtain ⟨T,ht,he,w,hw,hs,havg⟩ := tripleWeights_caratheodory hu
  have hsum : ∑ _ ∈ T, (N:ℝ) < ∑ W ∈ T, (q:ℝ) * w W := by
    rw [← mul_sum,hs,mul_one,sum_const,nsmul_eq_mul]
    exact_mod_cast (Nat.mul_le_mul_right N ht).trans_lt hbound
  obtain ⟨E,hE,hbig⟩ := exists_lt_of_sum_lt hsum
  obtain ⟨p,hp,hN,ha⟩ := extreme_tripleWeights_denominator (he E hE)
  choose a ha using ha
  have hca : TripleCounts p a := (he E hE).1.counts hp ha
  have hpq : p < q := by
    have hN' : p ≤ N := hN
    have : N ≤ (d+1)*N := Nat.le_mul_of_pos_left N (Nat.succ_pos d)
    omega
  let f := fun W => (q:ℝ) * w W - if E = W then (p:ℝ) else 0
  have hf (W) (hW : W ∈ T) : 0 ≤ f W := by
    unfold f
    split_ifs with heq
    · subst W
      have : (p:ℝ) ≤ N := by exact_mod_cast hN
      exact sub_nonneg.mpr (this.trans hbig.le)
    exact sub_nonneg.mpr (mul_nonneg (by positivity) (hw W hW))
  have htotal : ∑ W ∈ T, f W = (q:ℝ) - p := by
    simp [f,sum_sub_distrib,← mul_sum,hs,hE]
  have hr : (0:ℝ) < (q:ℝ) - p := sub_pos.mpr (by exact_mod_cast hpq)
  let R := T.centerMass f id
  have hR : TripleWeights R :=
    convex_tripleWeights.centerMass_mem hf (htotal.symm ▸ hr) (fun W hW => (he W hW).1)
  have hdiff (i j l) : 3 * ((q-p:ℕ):ℝ) * R i j l = (m i j l : ℝ) - a i j l := by
    have hres : ∑ W ∈ T, f W * W i j l = (q:ℝ) * U i j l - (p:ℝ) * E i j l := by
      simp only [f,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,hE,if_true,
        mul_assoc,← mul_sum,havg]
    have hR' : R i j l = ((q:ℝ) - p)⁻¹ * ∑ W ∈ T, f W * W i j l := by
      simp only [R,centerMass,htotal,Pi.smul_apply,smul_eq_mul,sum_apply,id_eq]
    have hU : 3 * (q:ℝ) * U i j l = (m i j l : ℝ) := by
      unfold U
      field_simp
    rw [Nat.cast_sub hpq.le,hR',hres,← ha,← hU]
    field_simp
    ring
  have hle (i j l) : a i j l ≤ m i j l := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← sub_nonneg,← hdiff]
    exact mul_nonneg (by positivity) (hR.nonneg i j l)
  have hrest : TripleCounts (q-p) (m-a) := by
    apply hR.counts (Nat.sub_pos_of_lt hpq)
    intro i j l
    rw [hdiff,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Nat.cast_sub (hle i j l)]
  apply hm.2
  refine ⟨p,q-p,a,m-a,hca,hrest,(Nat.add_sub_of_le hpq.le).symm,?_⟩
  funext i j l
  exact (Nat.add_sub_of_le (hle i j l)).symm

/-- A finite bound on the denominator suffices for exact packing at all scales. -/
theorem triplePacking_iff_bounded (r : V) :
    TriplePacking r ↔
      ∀ (q : ℕ) (m : V → V → V → ℕ), q ≤ (Fintype.card V ^ 3 + 1).factorial →
        TripleCounts q m → Packed r q m := by
  refine ⟨fun h q m _ => h q m,fun h => (triplePacking_iff_indecomposable r).mpr ?_⟩
  exact fun q m hm => h q m hm.denominator_le hm.1

#print axioms IndecomposableTriples.denominator_le
#print axioms triplePacking_iff_bounded
end
end FractionalCuts
