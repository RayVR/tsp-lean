import SquareSwitch.Flip

/-!
# The squares that separate two components

At a square with a free edge, select the pair opposite in color to that
edge. This unites all four vertices. Each separation that disappears
at this choice pays for one strict decrease of the rank.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Squares
variable (s : Squares g I) {i : I} {e : E} {A : Finset I}
    {P : Finset E} {f h : V → V}

def fee (P : Finset E) (i : I) := (P ∩ s.tile i).card

def event (f : V → V) (i : I) := if (changes g f ∩ s.tile i).Nonempty then 1 else 0

variable [Fintype V]

theorem local_count (hg : Quartic g) (hf : Labels g (color (s.mixed A) true) P f)
    (i : I) :
    (changes g f ∩ s.tile i).card = 2 * s.event f i := by
  unfold event
  split
  next h =>
    obtain ⟨e,he⟩ := h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    have h := s.crossing hg hf h₂ (mem_filter.mp h₁).2
    have heq : changes g f ∩ s.tile i = s.active (A ∆ {i}) i := by
      refine Subset.antisymm (fun z hz => ?_) (fun z hz => mem_inter.mpr
        ⟨h hz,(mem_inter.mp hz).1⟩)
      obtain ⟨hz,ht⟩ := mem_inter.mp hz
      exact s.in_other ht (mem_sdiff.mp (hf.paid hz)).2
    rw [heq,s.active_two,mul_one]
  next h =>
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero]

theorem event_fee (hg : Quartic g) (hf : Labels g (color (s.mixed A) true) P f)
    (i : I) :
    2 * s.event f i ≤ s.fee P i := by
  rw [← s.local_count hg hf]
  exact card_le_card (inter_subset_inter (hf.paid.trans sdiff_subset) Subset.rfl)

theorem exclusive (hg : Quartic g) (hf : Labels g (color (s.mixed A) true) P f)
    (hh : Labels g (color (s.mixed (A ∆ {i})) true) P h) :
    s.event f i + s.event h i ≤ 1 := by
  unfold event
  split
  next h =>
    obtain ⟨e,he⟩ := h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    have hj := s.joined hg hf hh h₂ (mem_filter.mp h₁).2
    split
    next hy =>
      obtain ⟨z,hz⟩ := hy
      obtain ⟨hz,ht⟩ := mem_inter.mp hz
      exact False.elim ((mem_filter.mp hz).2 (hj z ht))
    omega
  split <;> omega

variable [Fintype I]

def offset (P : Finset E) :=
  univ.filter fun i => ∃ e ∈ s.tile i, e ∉ P ∧ s.bit e = true

omit [Fintype V] in
theorem free_pair (hi : s.fee P i ≠ 4) (A : Finset I) :
    ∃ z ∈ s.active ((insert i A ∆ s.offset P) ∆ {i}) i, z ∉ P := by
  have hl : ¬ s.tile i ⊆ P := fun h =>
    hi (by rw [fee,inter_eq_right.mpr h,tile_four])
  by_cases h : i ∈ s.offset P
  · obtain ⟨z,hz,hp,hb⟩ := (mem_filter.mp h).2
    exact ⟨z, s.in_other hz (by simp [color,mixed,(mem_filter.mp hz).2,hb,mem_symmDiff,h]),hp⟩
  obtain ⟨z,hz,hp⟩ := not_subset.mp hl
  have hb : s.bit z ≠ true := fun hh => h (mem_filter.mpr ⟨mem_univ _,z,hz,hp,hh⟩)
  exact ⟨z,s.in_other hz (by simp [color,mixed,(mem_filter.mp hz).2,mem_symmDiff,h,hb]),hp⟩

theorem unite (hg : Quartic g) (hi : s.fee P i ≠ 4)
    (hf : Labels g (color (s.mixed (insert i A ∆ s.offset P)) true) P f) :
    ∀ z ∈ s.tile i, f (g z).1 = f (g z).2 := by
  intro z hz
  by_contra h
  obtain ⟨e,he,hn⟩ := s.free_pair hi A
  exact (mem_filter.mp (s.crossing hg hf hz h he)).2 (hf.flat _ (.inr hn))

theorem save (hg : Quartic g) (hi : s.fee P i ≠ 4)
    (hf : Labels g (color (s.mixed (A ∆ s.offset P)) true) P f)
    (hh : Labels g (color (s.mixed (insert i A ∆ s.offset P)) true) P h) :
    s.event f i + count (repairRank g (color (s.mixed (insert i A ∆ s.offset P)) true) P)
      ≤ count (repairRank g (color (s.mixed (A ∆ s.offset P)) true) P) := by
  have hc := connected_of_four_cuts hg.cuts
  have hj := s.unite hg hi hh
  have he : ∀ z ∈ color (s.mixed (A ∆ s.offset P)) true, h (g z).1 = h (g z).2 := by
    intro z hz
    by_cases hy : s.idx z = i
    · exact hj z (mem_filter.mpr ⟨mem_univ _,hy⟩)
    exact hh.flat z (.inl (by simpa [color,mixed,mem_symmDiff,hy] using hz))
  unfold event
  split
  next ht =>
    obtain ⟨e,he'⟩ := ht
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he'
    have := hf.decrease hh hc he (mem_filter.mp h₁).2 (hj e h₂)
    unfold count
    split_ifs <;> omega
  have hw := labels_le_repair_rank (s := color (s.mixed (A ∆ s.offset P)) true) (P := P)
    hc h (fun a ha => ha.elim (he a) (fun h => hh.flat a (.inr h)))
  rw [hh.exact_rank] at hw
  unfold count
  split_ifs <;> omega

omit [Fintype V] in
theorem total_fee (P : Finset E) : ∑ i, s.fee P i = P.card := by
  have h (i) : s.fee P i = (P.filter fun e => s.idx e = i).card := by
    unfold fee
    congr 1
    ext
    simp [tile]
  simp_rw [h]
  exact (card_eq_sum_card_fiberwise (f := s.idx) fun _ _ => mem_univ _).symm

theorem total_event (hg : Quartic g) (hf : Labels g (color (s.mixed A) true) P f)
    (hc : Eight g (color (s.mixed A) true)) :
    2 * count (repairRank g (color (s.mixed A) true) P) ≤ ∑ i, s.event f i := by
  have hu : ∑ i, 2 * s.event f i = (changes g f).card := by
    simp_rw [← s.local_count hg hf]
    exact s.total_fee _
  rw [← mul_sum] at hu
  have := hf.lower hc
  omega

end Squares

end
end RailBridge.SquareSwitch
