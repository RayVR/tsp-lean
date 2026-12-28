import SquareSwitch.Count

/-!
# Opposite choices on a square

If the two selected edges belong to distinct components, the switch
joins the components. To see this, intersect the old and new labels.
Parity forces both new edges to cross the same class of the intersection.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable (s : Switches g I) {i : I} {e : E} {A : Finset I}

theorem same (A : Finset I) {e : E} (he : s.idx e ≠ i) :
    e ∈ color (s.mixed (A ∆ {i})) true ↔ e ∈ color (s.mixed A) true := by
  simp [color,s.flip,he]

theorem in_other (he : e ∈ s.tile i) (hn : e ∉ color (s.mixed A) true) :
    e ∈ s.active (A ∆ {i}) i := by
  have h := (mem_filter.mp he).2
  refine mem_inter.mpr ⟨he,?_⟩
  simpa [color,s.flip,h] using hn

variable [Fintype V]

private theorem both {W : Type} [DecidableEq W] (hq : s.Square i) (hg : Quartic g)
    (f : V → W) (hf : ∀ z ∈ color (s.mixed (A ∆ {i})) true,
      s.idx z ≠ i → f (g z).1 = f (g z).2)
    (he : e ∈ s.active (A ∆ {i}) i) (hn : f (g e).1 ≠ f (g e).2) :
    s.active (A ∆ {i}) i ⊆ border g (univ.filter fun v => f v = f (g e).1) := by
  let B := A ∆ {i}
  let M := color (s.mixed B) true
  let U := univ.filter fun v => f v = f (g e).1
  have hs : M ∩ border g U ⊆ s.active B i := by
    intro z hz
    obtain ⟨hm,hb⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hm⟩
    by_contra hn
    have h := hf z hm hn
    exact mem_border.mp hb (by simp [U,h])
  have hp : 0 < (M ∩ border g U).card := by
    refine card_pos.mpr ⟨e,mem_inter.mpr ⟨(mem_inter.mp he).2,?_⟩⟩
    rw [mem_border]
    simp [U,Ne.symm hn]
  have ht : Even (M ∩ border g U).card :=
    even_inter_border (even_color (s.mixed_parity B) hg true) U
  rw [Nat.even_iff] at ht
  have heq := eq_of_subset_of_card_le hs (by rw [active_two _ _ _ hq]; omega)
  exact heq ▸ (inter_subset_right : M ∩ border g U ⊆ border g U)

variable {P : Finset E} {f h : V → V}

/-- Both new edges cross the old labels. -/
theorem across {W : Type} [DecidableEq W] {l : V → W}
    (hg : Quartic g) (hq : s.Square i)
    (hl : ∀ z ∈ color (s.mixed A) true, l (g z).1 = l (g z).2)
    (he : e ∈ s.tile i) (hn : l (g e).1 ≠ l (g e).2) :
    ∀ z ∈ s.active (A ∆ {i}) i, l (g z).1 ≠ l (g z).2 := by
  have he' := s.in_other he (show e ∉ color (s.mixed A) true from fun h => hn (hl e h))
  have hw := s.both hq hg l (fun z h hi => hl z ((s.same A hi).mp h)) he' hn
  exact fun z hz h => mem_border.mp (hw hz) (by simp [h])

/-- If one edge separates classes, the entire opposite pair does. -/
theorem exits (hg : Quartic g) (hq : s.Square i)
    (hf : ∀ z ∈ color (s.mixed A) true, f (g z).1 = f (g z).2)
    (hi : (changes g f ∩ s.tile i).Nonempty) :
    changes g f ∩ s.tile i = s.active (A ∆ {i}) i := by
  obtain ⟨e,he⟩ := hi
  obtain ⟨he,ht⟩ := mem_inter.mp he
  have hx := s.across hg hq hf ht (mem_filter.mp he).2
  refine Subset.antisymm (fun z hz => ?_) (fun z hz =>
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx z hz⟩,(mem_inter.mp hz).1⟩)
  obtain ⟨hz,ht'⟩ := mem_inter.mp hz
  exact s.in_other ht' (fun h => (mem_filter.mp hz).2 (hf z h))

/-- The switch unites all ends of the square. -/
theorem joined (hq : s.Square i) (hg : Quartic g) (hf : Labels g (color (s.mixed A) true) P f)
    (hh : Labels g (color (s.mixed (A ∆ {i})) true) P h)
    (he : e ∈ s.tile i) (hn : f (g e).1 ≠ f (g e).2) :
    ∀ z ∈ s.tile i, h (g z).1 = h (g z).2 := by
  let q (v) := (f v,h v)
  let B := A ∆ {i}
  let U := univ.filter fun v => q v = q (g e).1
  have hp : ∀ z ∈ color (s.mixed B) true, s.idx z ≠ i → q (g z).1 = q (g z).2 := by
    intro z hz hi
    exact Prod.ext (hf.flat z (.inl ((s.same A hi).mp hz))) (hh.flat z (.inl hz))
  have he' := s.in_other he (show e ∉ color (s.mixed A) true from fun h => hn (hf.flat _ (.inl h)))
  have hs : s.active B i ⊆ border g U :=
    s.both hq hg q hp he' (fun h => hn (congrArg Prod.fst h))
  have end_eq {v z} (hz : z ∈ s.tile i) (hv : z ∈ star g v) : h v = h (g e).1 := by
    obtain ⟨w,hw,hw'⟩ := s.next_at hv B
    rw [(mem_filter.mp hz).2] at hw
    have hh' := hh.flat w (.inl (mem_inter.mp hw).2)
    have hd := mem_border.mp (hs hw)
    have ha : h (g w).1 = h (g e).1 := by
      by_contra hb
      have hc : q (g w).1 ≠ q (g e).1 := fun h => hb (congrArg Prod.snd h)
      have hf' : q (g w).2 ≠ q (g e).1 := fun h => hb (hh'.trans (congrArg Prod.snd h))
      exact hd (by simp [U,hc,hf'])
    by_cases hv' : (g w).1 = v
    · exact hv' ▸ ha
    have h2 : (g w).2 = v := by simpa [Paired.star,hv'] using hw'
    exact h2 ▸ hh'.symm.trans ha
  intro z hz
  by_cases h : (g z).1 = (g z).2
  · rw [h]
  exact (end_eq hz (by simp [Paired.star,Ne.symm h] : z ∈ star g (g z).1)).trans
    (end_eq hz (by simp [Paired.star,h] : z ∈ star g (g z).2)).symm

end Switches

end
end RailBridge.SquareSwitch
