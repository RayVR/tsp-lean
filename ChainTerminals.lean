import TerminalChains

/-!
# Terminal component bounds

This file gives two lemmas for a single side `V` with terminal components.
The first lemma gives a lower bound on the mismatches of `f` on `τ` and `σ` from the number of terminals.
The second lemma uses `Respects τ S f` with three terminals of one color.
If a maximum of one free vertex has a different color, `f` has a constant value on `V`.
-/

namespace TerminalChains
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma part_injOn_tips
    {τ : V → V} {S : Finset (V × V)}
    (hne : ∀ B ∈ parts τ S, (free S B).Nonempty)
    (hsum : ∀ B ∈ parts τ S, (free S B).card + (tips τ B).card = 2) :
    Set.InjOn (part τ S) (tips τ univ : Set V) := by
  intro t₁ ht₁ t₂ ht₂ heq
  by_contra hne_t
  have ht₁' : τ t₁ = t₁ := (mem_filter.mp ht₁).2
  have ht₂' : τ t₂ = t₂ := (mem_filter.mp ht₂).2
  set B := part τ S t₁
  have hB : B ∈ parts τ S := part_mem τ S t₁
  have h1 : t₁ ∈ tips τ B := mem_filter.mpr ⟨self_mem τ S t₁, ht₁'⟩
  have h2 : t₂ ∈ tips τ B := mem_filter.mpr ⟨by rw [heq]; exact self_mem τ S t₂, ht₂'⟩
  have hpair : ({t₁, t₂} : Finset V) ⊆ tips τ B := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact h1
    · rw [mem_singleton.mp hx]
      exact h2
  have htips_ge : 2 ≤ (tips τ B).card := by
    calc
      2 = ({t₁, t₂} : Finset V).card := (card_pair hne_t).symm
      _ ≤ (tips τ B).card := card_le_card hpair
  have hfree_pos : 1 ≤ (free S B).card := (hne B hB).card_pos
  have htot := hsum B hB
  omega

private lemma exists_mismatch_in_part
    {τ σ : V → V} {S : Finset (V × V)} {f : V → Bool} {t u : V}
    (hσ : ∀ e ∈ S, σ e.1 = e.2)
    (hu : u ∈ part τ S t)
    (hftu : f t ≠ f u) :
    ∃ v ∈ part τ S t, f v ≠ f (τ v) ∨ f v ≠ f (σ v) := by
  classical
  by_contra hall
  push_neg at hall
  set B := part τ S t
  let g : V → Bool := fun x => if x ∈ B then f x else false
  have hg : Respects τ S g := by
    constructor
    · intro x
      have hlink : Linked τ S x (τ x) := fun h hh => hh.1 x
      have hiff : x ∈ B ↔ τ x ∈ B := by
        simp only [B, mem_part]
        have E := linked_equiv τ S
        exact ⟨fun h => E.trans h hlink, fun h => E.trans h (E.symm hlink)⟩
      by_cases hx : x ∈ B
      · have hτx : τ x ∈ B := hiff.mp hx
        simp only [g, hx, hτx, ↓reduceIte]
        exact (hall x hx).1
      · have hτx : τ x ∉ B := fun h => hx (hiff.mpr h)
        simp only [g, hx, hτx, ↓reduceIte]
    · intro e he
      have hlink : Linked τ S e.1 e.2 := fun h hh => hh.2 e he
      have hiff : e.1 ∈ B ↔ e.2 ∈ B := by
        simp only [B, mem_part]
        have E := linked_equiv τ S
        exact ⟨fun h => E.trans h hlink, fun h => E.trans h (E.symm hlink)⟩
      by_cases he1 : e.1 ∈ B
      · have he2 : e.2 ∈ B := hiff.mp he1
        simp only [g, he1, he2, ↓reduceIte]
        rw [← hσ e he]
        exact (hall e.1 he1).2
      · have he2 : e.2 ∉ B := fun h => he1 (hiff.mpr h)
        simp only [g, he1, he2, ↓reduceIte]
  have hgtu : g t = g u := (mem_part.mp hu) g hg
  have htB : t ∈ B := self_mem τ S t
  simp only [g, htB, hu, ↓reduceIte] at hgtu
  exact hftu hgtu

/-- The number of terminals is less than or equal to the total mismatches of `f` on `τ` and `σ`. -/
theorem tips_card_le_mismatch_add
    {τ σ : V → V} {S : Finset (V × V)} {f : V → Bool} {b c : Bool}
    (hσ : ∀ e ∈ S, σ e.1 = e.2)
    (hne : ∀ B ∈ parts τ S, (free S B).Nonempty)
    (hsum : ∀ B ∈ parts τ S, (free S B).card + (tips τ B).card = 2)
    (hbc : b ≠ c)
    (htips : ∀ x ∈ tips τ univ, f x = c)
    (hfree : ∀ x ∈ free S univ, f x = b) :
    (tips τ univ).card ≤
      (univ.filter (fun v => f v ≠ f (τ v))).card +
      (univ.filter (fun v => f v ≠ f (σ v))).card := by
  set Aτ := univ.filter (fun v => f v ≠ f (τ v))
  set Aσ := univ.filter (fun v => f v ≠ f (σ v))
  have hinj := part_injOn_tips hne hsum
  have hsub : (tips τ univ).image (part τ S) ⊆ (Aτ ∪ Aσ).image (part τ S) := by
    intro B hB
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hB
    obtain ⟨u, hu⟩ := hne (part τ S t) (part_mem τ S t)
    have huB : u ∈ part τ S t := (mem_sdiff.mp hu).1
    have huU : u ∈ free S univ := mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩
    have hftu : f t ≠ f u := by
      rw [htips t ht, hfree u huU]
      exact hbc.symm
    obtain ⟨v, hvB, hvmis⟩ := exists_mismatch_in_part hσ huB hftu
    refine mem_image.mpr ⟨v, ?_, ?_⟩
    · refine mem_union.mpr ?_
      rcases hvmis with h1 | h2
      · exact Or.inl (mem_filter.mpr ⟨mem_univ v, h1⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ v, h2⟩)
    · exact part_eq.mpr ((linked_equiv τ S).symm (mem_part.mp hvB))
  calc
    (tips τ univ).card
        = ((tips τ univ).image (part τ S)).card := (card_image_of_injOn hinj).symm
    _ ≤ ((Aτ ∪ Aσ).image (part τ S)).card := card_le_card hsub
    _ ≤ (Aτ ∪ Aσ).card := card_image_le
    _ ≤ Aτ.card + Aσ.card := card_union_le Aτ Aσ

/-- The color `f` is equal to `b` on all vertices of `V`.
This holds for `Respects τ S f`, three terminals with one color, and a maximum of one free vertex not equal to `b`. -/
theorem constant_of_respects
    {τ : V → V} {S : Finset (V × V)} {f : V → Bool} {b c : Bool}
    (hne : ∀ B ∈ parts τ S, (free S B).Nonempty)
    (hsum : ∀ B ∈ parts τ S, (free S B).card + (tips τ B).card = 2)
    (ht3 : (tips τ univ).card = 3)
    (htips : ∀ x ∈ tips τ univ, f x = c)
    (hf : Respects τ S f)
    (hbad : ((free S univ).filter (fun v => f v ≠ b)).card ≤ 1) :
    ∀ v : V, f v = b := by
  set D := (free S univ).filter (fun v => f v ≠ b)
  have hbc : b = c := by
    by_contra hne_bc
    have hinj := part_injOn_tips hne hsum
    have hsub : (tips τ univ).image (part τ S) ⊆ D.image (part τ S) := by
      intro B hB
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hB
      obtain ⟨u, hu⟩ := hne (part τ S t) (part_mem τ S t)
      have huB : u ∈ part τ S t := (mem_sdiff.mp hu).1
      have huU : u ∈ free S univ := mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩
      have hfu : f u ≠ b := by
        rw [← (mem_part.mp huB) f hf, htips t ht]
        exact Ne.symm hne_bc
      refine mem_image.mpr ⟨u, mem_filter.mpr ⟨huU, hfu⟩, ?_⟩
      exact part_eq.mpr ((linked_equiv τ S).symm (mem_part.mp huB))
    have hle : (tips τ univ).card ≤ D.card := by
      calc
        (tips τ univ).card
            = ((tips τ univ).image (part τ S)).card := (card_image_of_injOn hinj).symm
        _ ≤ (D.image (part τ S)).card := card_le_card hsub
        _ ≤ D.card := card_image_le
    omega
  have hfree : ∀ u ∈ free S univ, f u = b := by
    intro u hu
    by_contra hfu
    set B := part τ S u
    have hno_tip : tips τ B = ∅ := by
      refine eq_empty_iff_forall_not_mem.mpr ?_
      intro t ht
      have htB : t ∈ B := (mem_filter.mp ht).1
      have htU : t ∈ tips τ univ := mem_filter.mpr ⟨mem_univ t, (mem_filter.mp ht).2⟩
      have hft : f t = b := by rw [htips t htU, ← hbc]
      exact hfu (((mem_part.mp htB) f hf).trans hft)
    have hfree_card : (free S B).card = 2 := by
      have htot := hsum B (part_mem τ S u)
      rw [hno_tip, card_empty] at htot
      omega
    have hsub : free S B ⊆ D := by
      intro w hw
      have hwB : w ∈ B := (mem_sdiff.mp hw).1
      have hwU : w ∈ free S univ := mem_sdiff.mpr ⟨mem_univ w, (mem_sdiff.mp hw).2⟩
      have hfw : f w ≠ b := by
        rw [← (mem_part.mp hwB) f hf]
        exact hfu
      exact mem_filter.mpr ⟨hwU, hfw⟩
    have h2 : 2 ≤ D.card := by
      calc
        2 = (free S B).card := hfree_card.symm
        _ ≤ D.card := card_le_card hsub
    omega
  intro v
  obtain ⟨u, hu⟩ := hne (part τ S v) (part_mem τ S v)
  have huB : u ∈ part τ S v := (mem_sdiff.mp hu).1
  have huU : u ∈ free S univ := mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩
  exact ((mem_part.mp huB) f hf).trans (hfree u huU)

#print axioms tips_card_le_mismatch_add
#print axioms constant_of_respects

end TerminalChains
