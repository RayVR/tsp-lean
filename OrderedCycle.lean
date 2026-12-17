import PathSplitLift

/-!
A strict finite order defines one directed Hamiltonian cycle.
-/

namespace OrderedCycle

open Finset

noncomputable section

/-- The point `b` is in the open cyclic interval from `a` to `c`. -/
def Between {K : Type*} [LinearOrder K] (a b c : K) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

/-- The vertex `v` immediately follows `u` in the cyclic order from `f`. -/
def next {V K : Type*} [LinearOrder K] (f : V → K) (u v : V) : Prop :=
  u ≠ v ∧ ∀ w, ¬Between (f u) (f w) (f v)

/-- Three distinct points have one of the two cyclic orientations. -/
theorem between_trichotomy {K : Type*} [LinearOrder K]
    {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Between a b c ∨ Between a c b := by
  rcases lt_or_gt_of_ne hab with hab|hba <;>
    rcases lt_or_gt_of_ne hac with hac|hca <;>
    rcases lt_or_gt_of_ne hbc with hbc|hcb
  all_goals simp only [Between]
  all_goals aesop (add safe forward lt_trans)

private theorem next_exists_of_above {V K : Type*} [Fintype V] [LinearOrder V] [LinearOrder K]
    (f : V → K) (u : V)
    (hA : (univ.filter fun v => f u < f v).Nonempty) :
    ∃ v, next f u v := by
  obtain ⟨v,hv,hmin⟩ := exists_min_image (univ.filter fun v => f u < f v) f hA
  refine ⟨v,?_,?_⟩
  · intro huv
    subst v
    simp at hv
  · intro w hw
    have huv : f u < f v := by simpa using hv
    rcases hw with ⟨huw,hwv⟩|⟨hwv,hvu⟩|⟨hvu,huw⟩
    · have hwmem : w ∈ univ.filter fun z => f u < f z := by simp [huw]
      exact (not_lt_of_ge (hmin w hwmem)) hwv
    · exact (not_lt_of_ge huv.le) hvu
    · exact (not_lt_of_ge huv.le) hvu

private theorem next_exists_of_wrap {V K : Type*} [Fintype V] [LinearOrder V] [LinearOrder K]
    (hcard : 2 ≤ Fintype.card V) (f : V → K) (u : V)
    (hA : ¬(univ.filter fun v => f u < f v).Nonempty) :
    ∃ v, next f u v := by
  have hne : (univ.erase u).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_univ u)]
    simp only [card_univ]
    omega
  obtain ⟨v,hv,hmin⟩ := exists_min_image (univ.erase u) f hne
  refine ⟨v,(by simpa using hv : v ≠ u).symm,?_⟩
  intro w hw
  have hnone (z : V) : ¬f u < f z := by
    intro huz
    exact hA ⟨z,by simp [huz]⟩
  rcases hw with ⟨huw,hwv⟩|⟨hwv,hvu⟩|⟨hvu,huw⟩
  · exact hnone w huw
  · have hwu : w ≠ u := fun h => by subst w; exact (lt_irrefl _ (hwv.trans hvu))
    have hwmem : w ∈ univ.erase u := by simp [hwu]
    exact (not_lt_of_ge (hmin w hwmem)) hwv
  · exact hnone w huw

/-- Each vertex has a successor in the cyclic order. -/
theorem exists_next {V K : Type*} [Fintype V] [LinearOrder V] [LinearOrder K]
    (hcard : 2 ≤ Fintype.card V) (f : V → K) (u : V) :
    ∃ v, next f u v := by
  by_cases hA : (univ.filter fun v => f u < f v).Nonempty
  · exact next_exists_of_above f u hA
  · exact next_exists_of_wrap hcard f u hA

/-- A vertex has at most one successor. -/
theorem next_unique {V K : Type*} [LinearOrder K]
    (f : V → K) (hf : Function.Injective f) {u v w : V}
    (hv : next f u v) (hw : next f u w) : v = w := by
  by_contra hvw
  have huv : f u ≠ f v := fun h => hv.1 (hf h)
  have huw : f u ≠ f w := fun h => hw.1 (hf h)
  have hvw' : f v ≠ f w := fun h => hvw (hf h)
  rcases between_trichotomy huv huw hvw' with h|h
  · exact hw.2 v h
  · exact hv.2 w h

/-- Each vertex has a predecessor in the cyclic order. -/
theorem exists_prev {V K : Type*} [Fintype V] [LinearOrder V] [LinearOrder K]
    (hcard : 2 ≤ Fintype.card V) (f : V → K) (u : V) :
    ∃ v, next f v u := by
  let g : V → OrderDual K := fun v => f v
  obtain ⟨v,hv⟩ := exists_next hcard g u
  refine ⟨v,hv.1.symm,?_⟩
  intro w hw
  apply hv.2 w
  simp only [Between] at hw ⊢
  tauto

/-- A vertex has at most one predecessor. -/
theorem prev_unique {V K : Type*} [LinearOrder K]
    (f : V → K) (hf : Function.Injective f) {u v w : V}
    (hv : next f v u) (hw : next f w u) : v = w := by
  let g : V → OrderDual K := fun z => f z
  apply next_unique g hf (u := u)
  · refine ⟨hv.1.symm,?_⟩
    intro z hz
    apply hv.2 z
    simp only [Between] at hz ⊢
    tauto
  · refine ⟨hw.1.symm,?_⟩
    intro z hz
    apply hw.2 z
    simp only [Between] at hz ⊢
    tauto

/-- A cyclic successor pair cannot occur in the opposite direction. -/
theorem not_next_reverse {V K : Type*} [Fintype V] [LinearOrder V] [LinearOrder K]
    (hcard : 3 ≤ Fintype.card V) (f : V → K) (hf : Function.Injective f)
    {u v : V} (huv : next f u v) : ¬next f v u := by
  intro hvu
  have hex : ∃ w : V, w ∉ ({u,v} : Finset V) := by
    by_contra hn
    push_neg at hn
    have hsub : (univ : Finset V) ⊆ {u,v} := by
      intro z _
      exact hn z
    have hc := card_le_card hsub
    simp only [card_univ] at hc
    have huv' : u ≠ v := huv.1
    simp [huv'] at hc
    omega
  obtain ⟨w,hw⟩ := hex
  simp only [mem_insert,mem_singleton,not_or] at hw
  have hwU : w ≠ u := hw.1
  have hwV : w ≠ v := hw.2
  have hfu : f u ≠ f v := fun h => huv.1 (hf h)
  have huw : f u ≠ f w := fun h => hwU (hf h).symm
  have hvw : f v ≠ f w := fun h => hwV (hf h).symm
  rcases between_trichotomy hfu huw hvw with h|h
  · apply hvu.2 w
    simp only [Between] at h ⊢
    tauto
  · exact huv.2 w h

/-- The directed indicator of the cyclic successor relation. -/
def x {Ω V K : Type*} [LinearOrder K] (f : Ω → V → K) (u v : V) (ω : Ω) : ℝ :=
  by classical exact if next (f ω) u v then 1 else 0

/-- The directed path from `a` to `b` in the cyclic order. -/
def p {Ω V K : Type*} [LinearOrder K] (f : Ω → V → K)
    (a b u v : V) (ω : Ω) : ℝ :=
  by
    classical
    exact if u = a ∨ Between (f ω a) (f ω u) (f ω b) then x f u v ω else 0

#print axioms exists_next
#print axioms between_trichotomy
#print axioms next_unique
#print axioms exists_prev
#print axioms prev_unique
#print axioms not_next_reverse

end

end OrderedCycle
