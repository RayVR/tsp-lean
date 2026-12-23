import ManyPairs.Length

/-!
# A cut cannot contain one low edge and one high pair

Flip the label at a nonroot search center. Every search link then has equal labels.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)}
    {D M : Finset E} {c : SearchGroup V E} {e : E}

/-- A nonroot large group cannot give a cut that consists of one low edge and one high pair. -/
theorem cut_ne_insert_high_pair_nonroot
    (h : SearchGroups g r (univ.erase r) L)
    (hl : ∀ a, (g a).1 ≠ (g a).2)
    (hd : SearchQuota g r L D)
    (dmax : ∀ v, (star g v).card ≤ 4)
    (hc : c ∈ L) (hcr : c.center ≠ r) (hsize : 3 ≤ c.edges.card)
    (hM : M ⊆ star g c.center \ D) (hMcard : M.card = 2)
    (heD : e ∈ D) (heM : e ∉ M) (f : V → Bool) :
    (univ.filter fun a => f (g a).1 ≠ f (g a).2) ≠ insert e M := by
  intro hcut
  obtain ⟨b, hb, hp⟩ := h.parent_outside hc
    (mem_erase.mpr ⟨hcr, mem_univ _⟩)
  have hcsub := (h.incident c hc).2
  have hcstrict : c.edges ⊂ star g c.center := by
    refine ⟨hcsub, fun heq => ?_⟩
    exact (mem_sdiff.mp hp).2 (heq (mem_sdiff.mp hp).1)
  have hclt := card_lt_card hcstrict
  have hstar4 : (star g c.center).card = 4 := by
    have := dmax c.center
    omega
  have hc3 : c.edges.card = 3 := by omega
  have hlow : (D ∩ c.edges).card = 2 := by
    have hquota := (hd c hc).2
    rw [if_pos ⟨hcr, hsize, by omega⟩] at hquota
    omega
  have hlowSub : D ∩ c.edges ⊆ star g c.center ∩ D := by
    intro a ha
    exact mem_inter.mpr ⟨hcsub (mem_inter.mp ha).2, (mem_inter.mp ha).1⟩
  have hpartition := card_sdiff_add_card_inter (star g c.center) D
  have hhighCard : (star g c.center \ D).card = 2 := by
    have hMle := card_le_card hM
    have hlowLe := card_le_card hlowSub
    omega
  have hMfull : M = star g c.center \ D :=
    eq_of_subset_of_card_le hM (by rw [hMcard, hhighCard])
  let z := c.center
  let f' : V → Bool := fun v => if v = z then !(f v) else f v
  have hlink (a : SearchGroup V E) (ha : a ∈ L) :
      f' (g a.link).1 = f' (g a.link).2 := by
    by_cases hs : a.link ∈ star g z
    · have haM : a.link ∈ M := by
        rw [hMfull]
        exact mem_sdiff.mpr ⟨hs, (hd a ha).1⟩
      have hcross : f (g a.link).1 ≠ f (g a.link).2 := by
        have hi : a.link ∈ insert e M := mem_insert_of_mem haM
        rw [← hcut] at hi
        exact (mem_filter.mp hi).2
      rcases (CycleMidpoint.star_iff hl).mp hs with hs | hs
      · have hn : (g a.link).2 ≠ z := fun heq => hl a.link (hs.trans heq.symm)
        cases h₁ : f (g a.link).1 <;> cases h₂ : f (g a.link).2 <;>
          simp_all [f', z]
      · have hn : (g a.link).1 ≠ z := fun heq => hl a.link (heq.trans hs.symm)
        cases h₁ : f (g a.link).1 <;> cases h₂ : f (g a.link).2 <;>
          simp_all [f', z]
    · have hne : a.link ≠ e := fun heq => (hd a ha).1 (heq ▸ heD)
      have hnM : a.link ∉ M := fun hm => hs (mem_sdiff.mp (hM hm)).1
      have hncut : a.link ∉ univ.filter fun d => f (g d).1 ≠ f (g d).2 := by
        rw [hcut]
        simp [hne, hnM]
      have heq : f (g a.link).1 = f (g a.link).2 := by
        simpa only [mem_filter, mem_univ, true_and, not_not] using hncut
      have hn₁ : (g a.link).1 ≠ z := fun hz => hs
        ((CycleMidpoint.star_iff hl).mpr (.inl hz))
      have hn₂ : (g a.link).2 ≠ z := fun hz => hs
        ((CycleMidpoint.star_iff hl).mpr (.inr hz))
      simpa only [f', if_neg hn₁, if_neg hn₂] using heq
  have hconstant (v : V) : f' r = f' v := by
    by_cases hvr : v = r
    · rw [hvr]
    exact h.connect f' (fun a ha => ⟨a.link, (h.incident a ha).1, hlink a ha⟩) v
      (mem_erase.mpr ⟨hvr, mem_univ _⟩)
  have hcutStar : (univ.filter fun a => f (g a).1 ≠ f (g a).2) = star g z := by
    ext a
    have heq : f' (g a).1 = f' (g a).2 :=
      (hconstant (g a).1).symm.trans (hconstant (g a).2)
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hcross
      by_contra hnstar
      have hn₁ : (g a).1 ≠ z := fun hz => hnstar
        ((CycleMidpoint.star_iff hl).mpr (.inl hz))
      have hn₂ : (g a).2 ≠ z := fun hz => hnstar
        ((CycleMidpoint.star_iff hl).mpr (.inr hz))
      exact hcross (by simpa only [f', if_neg hn₁, if_neg hn₂] using heq)
    · intro hstar
      rcases (CycleMidpoint.star_iff hl).mp hstar with h₁ | h₂
      · have hn₂ : (g a).2 ≠ z := fun hz => hl a (h₁.trans hz.symm)
        have hnot : Bool.not (f (g a).1) = f (g a).2 := by
          simpa only [f', if_pos h₁, if_neg hn₂] using heq
        intro hsame
        rw [hsame] at hnot
        cases hvalue : f (g a).2 <;> simp [hvalue] at hnot
      · have hn₁ : (g a).1 ≠ z := fun hz => hl a (hz.trans h₂.symm)
        have hnot : Bool.not (f (g a).2) = f (g a).1 := by
          simpa only [f', if_neg hn₁, if_pos h₂] using heq.symm
        intro hsame
        rw [hsame] at hnot
        cases hvalue : f (g a).2 <;> simp [hvalue] at hnot
  have heq : insert e M = star g c.center := by
    rw [← hcutStar, hcut]
  have hcard := congrArg Finset.card heq
  rw [card_insert_of_not_mem heM, hMcard, hstar4] at hcard
  omega

#print axioms cut_ne_insert_high_pair_nonroot

end
end RailBridge.Paired
