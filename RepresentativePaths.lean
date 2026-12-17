import OrderedSplit

/-!
Representative vertices partition a cyclic order into directed segments.
-/

namespace OrderedCycle

open Finset

noncomputable section

private theorem not_between_same {K : Type*} [LinearOrder K] (a u : K) :
    ¬Between a u a := by
  intro h
  rcases h with h|h|h
  · exact (lt_asymm h.1 h.2).elim
  · exact (lt_irrefl _ h.2).elim
  · exact (lt_irrefl _ h.1).elim

private theorem not_between_left {K : Type*} [LinearOrder K] (a b : K) :
    ¬Between a a b := by
  intro h
  rcases h with h|h|h
  · exact (lt_irrefl _ h.1).elim
  · exact (lt_asymm h.1 h.2).elim
  · exact (lt_irrefl _ h.2).elim

private theorem between_split {K : Type*} [LinearOrder K]
    {a u b w : K} (hu : Between a u b) (hw : Between a w b) (hwu : w ≠ u) :
    Between a w u ∨ Between u w b := by
  have haw : a ≠ w := by intro h; subst w; exact not_between_left _ _ hw
  have hau : a ≠ u := by intro h; subst u; exact not_between_left _ _ hu
  rcases between_trichotomy haw hau hwu with h|h
  · exact Or.inl h
  · right
    simp only [Between] at hu hw h ⊢
    rcases hu with hu|hu|hu <;> rcases hw with hw|hw|hw <;> rcases h with h|h|h
    all_goals aesop (add safe forward lt_trans)

private theorem overlapping_segments {K : Type*} [LinearOrder K]
    {a b c d u : K} (hac : a ≠ c)
    (hu : Between a u b) (hv : Between c u d) :
    Between a c b ∨ Between c a d := by
  have hau : a ≠ u := by intro h; subst u; exact not_between_left _ _ hu
  have hcu : c ≠ u := by intro h; subst u; exact not_between_left _ _ hv
  rcases between_trichotomy hac hau hcu with h|h
  · left
    simp only [Between] at hu h ⊢
    rcases hu with hu|hu|hu <;> rcases h with h|h|h
    all_goals aesop (add safe forward lt_trans)
  · right
    simp only [Between] at hv h ⊢
    rcases hv with hv|hv|hv <;> rcases h with h|h|h
    all_goals aesop (add safe forward lt_trans)

/-- One restricted successor segment contains each full successor edge. -/
theorem unique_representative_segment
    {V W : Type*} [Fintype W] [LinearOrder W]
    (f : V → ℕ) (hf : Function.Injective f)
    (e : W ↪ V) (hcard : 2 ≤ Fintype.card W)
    {u v : V} (_huv : next f u v) :
    ∃! z : W × W,
      next (fun i ↦ f (e i)) z.1 z.2 ∧
        (u = e z.1 ∨ Between (f (e z.1)) (f u) (f (e z.2))) := by
  classical
  let g : W → ℕ := fun i ↦ f (e i)
  have hg : Function.Injective g := hf.comp e.injective
  have unique {a b c d : W}
      (hab : next g a b) (huab : u = e a ∨ Between (g a) (f u) (g b))
      (hcd : next g c d) (hucd : u = e c ∨ Between (g c) (f u) (g d)) :
      (a,b) = (c,d) := by
    have hac : a = c := by
      by_contra hac
      rcases huab with hua|hua <;> rcases hucd with huc|huc
      · exact hac (e.injective (hua.symm.trans huc))
      · apply hcd.2 a
        simpa [g,hua] using huc
      · apply hab.2 c
        simpa [g,huc] using hua
      · rcases overlapping_segments (show g a ≠ g c from fun h ↦ hac (hg h)) hua huc with h|h
        · exact hab.2 c h
        · exact hcd.2 a h
    subst c
    have hbd := next_unique g hg hab hcd
    subst d
    rfl
  by_cases hu : ∃ i : W, u = e i
  · obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,hab⟩ := exists_next hcard g a
    refine ⟨(a,b),⟨hab,Or.inl rfl⟩,?_⟩
    intro z hz
    exact unique hz.1 hz.2 hab (Or.inl rfl)
  · let h : Option W → ℕ
        | none => f u
        | some i => g i
    have hh : Function.Injective h := by
      intro i j hij
      cases i with
      | none =>
          cases j with
          | none => rfl
          | some j => exact (hu ⟨j,hf hij⟩).elim
      | some i =>
          cases j with
          | none => exact (hu ⟨i,(hf hij).symm⟩).elim
          | some j => exact congrArg some (hg hij)
    let rank : Option W → WithTop W
      | none => ⊤
      | some i => i
    letI : LinearOrder (Option W) := LinearOrder.lift' rank (by
      intro i j hij
      cases i <;> cases j <;> simp_all [rank])
    have hcard' : 3 ≤ Fintype.card (Option W) := by simp; omega
    obtain ⟨oa,hoa⟩ := exists_prev (by omega : 2 ≤ Fintype.card (Option W)) h none
    obtain ⟨ob,hob⟩ := exists_next (by omega : 2 ≤ Fintype.card (Option W)) h none
    cases oa with
    | none => exact (hoa.1 rfl).elim
    | some a =>
      cases ob with
      | none => exact (hob.1 rfl).elim
      | some b =>
        have huab : Between (g a) (f u) (g b) := by
          have hga : g a ≠ f u := fun heq ↦ hu ⟨a,hf heq.symm⟩
          have hgb : f u ≠ g b := fun heq ↦ hu ⟨b,hf heq⟩
          have hab : g a ≠ g b := by
            intro heq
            have hab' : a = b := hg heq
            subst b
            exact not_next_reverse hcard' h hh hoa hob
          rcases between_trichotomy hga hab hgb with hbetween|hbetween
          · exact hbetween
          · exact (hoa.2 (some b) hbetween).elim
        have hab : next g a b := by
          have habne : a ≠ b := by
            intro heq
            subst b
            exact not_between_same _ _ huab
          refine ⟨habne,?_⟩
          intro w hw
          have hwu : g w ≠ f u := fun heq ↦ hu ⟨w,hf heq.symm⟩
          rcases between_split huab hw hwu with haw|hwb
          · exact hoa.2 (some w) haw
          · exact hob.2 (some w) hwb
        refine ⟨(a,b),⟨hab,Or.inr huab⟩,?_⟩
        intro z hz
        exact unique hz.1 hz.2 hab (Or.inr huab)

/-- Restricted successor paths sum to the full successor indicator. -/
theorem sum_representative_paths
    {V W Ω : Type*} [Fintype W] [LinearOrder W]
    (f : Ω → V → ℕ) (hf : ∀ ω, Function.Injective (f ω))
    (e : W ↪ V) (hcard : 2 ≤ Fintype.card W)
    (u v : V) (ω : Ω) :
    x f u v ω = ∑ z : W × W,
      x (fun ω i ↦ f ω (e i)) z.1 z.2 ω * p f (e z.1) (e z.2) u v ω := by
  classical
  by_cases huv : next (f ω) u v
  · obtain ⟨z,hz,hunique⟩ := unique_representative_segment
      (f ω) (hf ω) e hcard huv
    rw [sum_eq_single z]
    · simp [x,p,huv,hz.1,hz.2]
    · intro w _ hwz
      by_cases hw : next (fun i ↦ f ω (e i)) w.1 w.2 ∧
          (u = e w.1 ∨ Between (f ω (e w.1)) (f ω u) (f ω (e w.2)))
      · exact (hwz (hunique w hw)).elim
      · rcases not_and_or.mp hw with hw|hw <;> simp [x,p,hw]
    · simp
  · simp [x,p,huv]

#print axioms unique_representative_segment
#print axioms sum_representative_paths

end

end OrderedCycle
