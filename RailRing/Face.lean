import RailRing.Formula
import RingWeight
import RingData
import TourHull

/-!
# The binary parity inequalities on a ring of unit edges

Each tour in a mixture inherits all zero and unit entries.
On the ring these entries force one crossing of each slot.
A tour must then use an edge off each two-lap pattern.
-/

namespace RailRing
open Finset PrismBarrier TourHull
noncomputable section

variable {n : ℕ} [NeZero n] {x y : City n → City n → ℝ}

/-- One unit edge in each column. All other edges join consecutive columns. -/
structure OnRing (x : City n → City n → ℝ) : Prop where
  unit : ∀ i, x (i,false) (i,true) = 1
  near : ∀ i j a b, i ≠ j → i+1 ≠ j → j+1 ≠ i → x (i,a) (j,b) = 0

theorem OnRing.balanced (hr : OnRing x) (hn : 3 ≤ n)
    (hx : FractionalCuts.SubtourFeasible x) : Balanced (transition x) 1 :=
  ⟨fun i a b => hx.nonneg (i,a) (i+1,!b), bundle_unit hn hx hr.unit hr.near,
    ring_flow_balance hn hx hr.unit hr.near (bundle_unit hn hx hr.unit hr.near)⟩

private theorem misses_tour {r : City n} (hn : 3 ≤ n)
    (hx : x ∈ points r) (hr : OnRing x) (f : Word n) (hf : Twisted f) :
    1 ≤ misses (transition x) f := by
  have hb := hr.balanced hn hx.1
  have hi (i a b) : transition x i a b = 0 ∨ transition x i a b = 1 := hx.2.1 _ _
  have hopen : ¬Closed (transition x) := by
    intro h
    have he := h.rows hb 0 false
    rw [Fintype.sum_bool] at he
    rcases hi 0 false true with ht|ht <;> rcases hi 0 false false with hs|hs <;>
      linarith
  unfold Closed at hopen
  obtain ⟨u,hu⟩ := not_forall.mp hopen
  obtain ⟨i,he⟩ := hf.miss u
  have hp := not_not.mp hu i
  rw [he] at hp
  have hv := (hi _ _ _).resolve_left hp.ne'
  unfold misses
  refine hv.ge.trans ?_
  exact (single_le_sum (f := fun a => transition x i a (!step f i a))
    (fun a _ => hb.nonneg _ _ _) (mem_univ (u i))).trans
      (single_le_sum (f := fun j => ∑ a, transition x j a (!step f j a))
      (fun j _ => sum_nonneg fun a _ => hb.nonneg j a _) (mem_univ i))

private def Box (x : City n → City n → ℝ) := ∀ u v, x u v ∈ Set.Icc (0:ℝ) 1

private theorem inherited {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hx : Box x) (hy : Box y) (h : OnRing (a • x + b • y)) : OnRing x where
  unit i := by
    have he := h.unit i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    have hu := mul_le_mul_of_nonneg_left (hy (i,false) (i,true)).2 hb
    exact le_antisymm (hx _ _).2 (le_of_mul_le_mul_left (by linarith) ha)
  near i j s t h₁ h₂ h₃ := by
    have he := h.near i j s t h₁ h₂ h₃
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    have hu := mul_nonneg hb (hy (i,s) (j,t)).1
    exact le_antisymm (le_of_mul_le_mul_left (by linarith) ha) (hx _ _).1

theorem hull_misses (hn : 3 ≤ n) {r : City n} (hx : x ∈ convexHull ℝ (points r))
    (hr : OnRing x) (f : Word n) (hf : Twisted f) :
    1 ≤ misses (transition x) f := by
  let K := {y : City n → City n → ℝ | Box y ∧ (OnRing y → 1 ≤ misses (transition y) f)}
  have hsub : points r ⊆ K := by
    intro y hy
    refine ⟨fun a b => ?_, fun h => misses_tour hn hy h f hf⟩
    rcases hy.2.1 a b with he|he <;> simp [he]
  have hconv : Convex ℝ K := by
    intro y hy z hz a b ha hb hab
    refine ⟨?_,fun h => ?_⟩
    · intro u v
      simp only [Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨add_nonneg (mul_nonneg ha (hy.1 u v).1) (mul_nonneg hb (hz.1 u v).1),
        (add_le_add (mul_le_mul_of_nonneg_left (hy.1 u v).2 ha)
          (mul_le_mul_of_nonneg_left (hz.1 u v).2 hb)).trans (by linarith)⟩
    · rcases ha.eq_or_lt with he|ha'
      · rw [← he, zero_add] at hab
        simpa [← he,hab] using hz.2 (by simpa [← he,hab] using h)
      rcases hb.eq_or_lt with he|hb'
      · rw [← he, add_zero] at hab
        simpa [← he,hab] using hy.2 (by simpa [← he,hab] using h)
      have h1 := hy.2 (inherited ha' hb hab hy.1 hz.1 h)
      rw [add_comm] at h
      have h2 := hz.2 (inherited hb' ha (by linarith) hz.1 hy.1 h)
      have he : misses (transition (a • y + b • z)) f =
          a * misses (transition y) f + b * misses (transition z) f := by
        simp only [misses, transition, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          sum_add_distrib, mul_sum]
      rw [he]
      linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  exact (convexHull_min hsub hconv hx).2 hr

#print axioms hull_misses

end
end RailRing
