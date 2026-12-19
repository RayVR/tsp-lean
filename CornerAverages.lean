import CutParityTriangle
import CutParityObstruction

/-!
# Eight choices suffice at a boundary for fixed edge costs

Each corner has a finite list. Keep a least-cost member for each pattern across the three lists.
This gives a simultaneous cost bound on the full triangle.
-/
namespace CutParityLaw

open Finset

noncomputable section

/-- Mean of a function on the eight patterns. -/
def mean (w : Fin 4 → Bool → ℝ) (c : Pattern → ℝ) : ℝ :=
  ∑ p : Pattern, w p.1 p.2 * c p

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {r : Ω → Pattern}
    {w : Fin 4 → Bool → ℝ}

theorem Projects.mean_eq (h : Projects μ r w) (f : Pattern → ℝ) :
    mean w f = ∑ x, μ x * f (r x) := by
  unfold mean
  unfold Projects at h
  simp_rw [← h,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem mean_le (hw : Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2/3)
    {c : Pattern → ℝ} {C : ℝ} (h : ∀ k, mean (corner k) c ≤ C) :
    mean w c ≤ C := by
  obtain ⟨a,b,d,ha,hb,hd,hs,hp⟩ := triangle_iff.mp hw
  have he : mean w c = a * mean (corner 0) c +
      b * mean (corner 1) c + d * mean (corner 2) c := by
    simp only [mean,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [hp]
    ring
  rw [he]
  calc
    _ ≤ a * C + b * C + d * C := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (h 0) ha) (mul_le_mul_of_nonneg_left (h 1) hb))
      (mul_le_mul_of_nonneg_left (h 2) hd)
    _ = C := by rw [← add_mul,← add_mul,hs,one_mul]

theorem corner_valid (k : Fin 3) :
    Complementary (corner k) ∧ FeasibleRegion (corner k) ∧ xorMass (corner k) 0 3 ≤ 2/3 := by
  apply triangle_iff.mpr
  fin_cases k
  · exact ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
  · exact ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
  · exact ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩

private theorem covered (p : Pattern) : ∃ k, 0 < corner k p.1 p.2 := by
  obtain ⟨s,b⟩ := p
  by_cases hs : s = 3
  · subst s
    exact ⟨1,by simp +decide [corner]⟩
  refine ⟨0,?_⟩
  fin_cases s <;> simp +decide [corner] at hs ⊢

/-- Take one least-cost choice for each pattern, with the same limit at all corners. -/
theorem select_by_parent {Y : Type} (valid : Pattern → Y → Prop) (cost : Y → ℝ) (C : ℝ)
    (h : ∀ k : Fin 3, ∃ (I : Type) (_ : Fintype I) (ν : I → ℝ) (q : I → Pattern) (y : I → Y),
      (∀ x, 0 ≤ ν x) ∧ Projects ν q (corner k) ∧ (∀ x, valid (q x) (y x)) ∧
      (∑ x, ν x * cost (y x)) ≤ C) :
    ∃ m : Pattern → Y, (∀ p, valid p (m p)) ∧
      ∀ k, mean (corner k) (fun p => cost (m p)) ≤ C := by
  classical
  choose I hi ν q y hn hp hv hcost using h
  letI (k : Fin 3) : Fintype (I k) := hi k
  let S (p : Pattern) := univ.filter fun i : Σ k, I k => q i.1 i.2 = p
  have hs (p) : (S p).Nonempty := by
    obtain ⟨k,hk⟩ := covered p
    rw [← hp k p.1 p.2] at hk
    obtain ⟨i,_,he⟩ := exists_ne_zero_of_sum_ne_zero hk.ne'
    exact ⟨⟨k,i⟩,mem_filter.mpr ⟨mem_univ _,Classical.byContradiction fun h' => he (if_neg h')⟩⟩
  choose a ha hmin using fun p => exists_min_image (S p)
    (fun i => cost (y i.1 i.2)) (hs p)
  refine ⟨fun p => y (a p).1 (a p).2,?_,?_⟩
  · intro p
    have he : q (a p).1 (a p).2 = p := (mem_filter.mp (ha p)).2
    have hg := hv (a p).1 (a p).2
    rw [he] at hg
    exact hg
  intro k
  rw [(hp k).mean_eq]
  refine le_trans (sum_le_sum fun x _ => ?_) (hcost k)
  exact mul_le_mul_of_nonneg_left
    (hmin (q k x) ⟨k,x⟩ (mem_filter.mpr ⟨mem_univ _,rfl⟩)) (hn k x)

#print axioms Projects.mean_eq
#print axioms mean_le
#print axioms corner_valid
#print axioms select_by_parent

end
end CutParityLaw
