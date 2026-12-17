import ConePenalty

namespace ConePenalty
open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point in a polyhedral cone splits into a point on the face and a remainder.
One constant bounds the mass of the remainder for all points. -/
theorem split (B : Finset (E →ₗ[ℝ] ℝ)) (p mass : E →ₗ[ℝ] ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, (∀ f ∈ B, 0 ≤ f x) → 0 ≤ p x →
      ∃ a b, x = a + b ∧ (∀ f ∈ B, 0 ≤ f a) ∧ (∀ f ∈ B, 0 ≤ f b) ∧
        p a = 0 ∧ mass b ≤ K * p x := by
  classical
  let F := insert p B
  let pos (x : E) := F.filter fun f => 0 < f x
  let fits (I : Finset (E →ₗ[ℝ] ℝ)) (x : E) :=
    (∀ f ∈ F, 0 ≤ f x) ∧ pos x = I ∧ 0 < p x
  have choose_one (I : Finset (E →ₗ[ℝ] ℝ)) :
      ∃ L : ℝ, (∃ x, fits I x) → ∃ y, fits I y ∧ mass y ≤ L * p y := by
    by_cases h : ∃ x, fits I x
    · obtain ⟨y,hy⟩ := h
      refine ⟨mass y / p y,fun _ => ⟨y,hy,?_⟩⟩
      rw [div_mul_cancel₀ _ hy.2.2.ne']
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose L hL using choose_one
  let K := ∑ I ∈ F.powerset, |L I|
  refine ⟨K,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro x hB hp
  have hF : ∀ f ∈ F, 0 ≤ f x := by
    intro f hf
    rcases mem_insert.mp hf with rfl | h
    · exact hp
    · exact hB _ h
  clear hp hB
  induction x using WellFounded.induction (measure fun y => (pos y).card).wf with
  | h x ih =>
    have hp := hF p (mem_insert_self _ _)
    rcases hp.eq_or_lt with he | hpos
    · refine ⟨x,0,(add_zero _).symm,fun f hf => hF f (mem_insert_of_mem hf),
        fun f _ => (map_zero f).ge,he.symm,?_⟩
      rw [map_zero,← he,mul_zero]
    obtain ⟨y,⟨hy,hxy,hpy⟩,hmy⟩ := hL (pos x) ⟨x,hF,rfl,hpos⟩
    have hK : L (pos x) ≤ K :=
      (le_abs_self _).trans (single_le_sum (f := fun I => |L I|) (fun _ _ => abs_nonneg _)
        (mem_powerset.mpr (filter_subset _ _)))
    have hmy' := hmy.trans (mul_le_mul_of_nonneg_right hK hpy.le)
    have hne : (pos x).Nonempty :=
      ⟨p,mem_filter.mpr ⟨mem_insert_self _ _,hpos⟩⟩
    obtain ⟨g,hg,hmin⟩ := exists_min_image (pos x) (fun f => f x / f y) hne
    let t := g x / g y
    have hgx : 0 < g x := (mem_filter.mp hg).2
    have hgy : 0 < g y := (mem_filter.mp (hxy.symm ▸ hg : g ∈ pos y)).2
    have ht : 0 < t := div_pos hgx hgy
    let z := x - t • y
    have hz (f : E →ₗ[ℝ] ℝ) : f z = f x - t * f y := by
      rw [show z = x - t • y from rfl,map_sub,map_smul,smul_eq_mul]
    have hFz : ∀ f ∈ F, 0 ≤ f z := by
      intro f hf
      rw [hz]
      rcases (hy f hf).eq_or_lt with hzero | hlt
      · simpa [← hzero] using hF f hf
      have hf' : f ∈ pos y := mem_filter.mpr ⟨hf,hlt⟩
      exact sub_nonneg.mpr ((le_div_iff₀ hlt).mp (hmin f (hxy ▸ hf')))
    have hsub : pos z ⊂ pos x := by
      constructor
      · intro f hf
        obtain ⟨hf,hfz⟩ := mem_filter.mp hf
        rw [hz] at hfz
        exact mem_filter.mpr ⟨hf,lt_of_le_of_lt (mul_nonneg ht.le (hy f hf)) (sub_pos.mp hfz)⟩
      · intro hh
        have hgz : 0 < g z := (mem_filter.mp (hh hg)).2
        rw [hz,show t = _ from rfl,div_mul_cancel₀ _ hgy.ne',sub_self] at hgz
        exact (lt_irrefl _) hgz
    obtain ⟨a,b,he,ha,hb,hpa,hmb⟩ := ih z (card_lt_card hsub) hFz
    refine ⟨a,b + t • y,?_,ha,?_,hpa,?_⟩
    · rw [← add_assoc,← he]
      exact (sub_add_cancel _ _).symm
    · intro f hf
      rw [map_add,map_smul,smul_eq_mul]
      exact add_nonneg (hb f hf) (mul_nonneg ht.le (hy f (mem_insert_of_mem hf)))
    · rw [hz] at hmb
      rw [map_add,map_smul,smul_eq_mul]
      linarith only [hmb,mul_le_mul_of_nonneg_left hmy' ht.le]

#print axioms split
end ConePenalty
