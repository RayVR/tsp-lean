import CubicLinks.OneSide
import CubicLinks.Eight

/-!
# Two cubic graphs of minimum cut three with a common matching

The cycles of a given pair of colors can use different partitions
on the two sides. A cut that misses the matching must split each
side. A missing internal color makes the contribution on each side even.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {b : V → Bool}

/-- The common partition test remains necessary. -/
theorem Shares.sixAcross (hs : Shares g k Z) : SixAcross g k Z := by
  intro f hf
  have h := hs (fun _ => f) (fun _ e he => hf e (false_iff.mp he).1)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc] at h
  refine h.trans (card_le_card ?_)
  intro e he
  obtain ⟨ht,hu⟩ := mem_inter.mp he
  obtain ⟨_,_,hv⟩ := mem_biUnion.mp hu
  exact mem_sdiff.mpr ⟨hv,(mem_sdiff.mp ht).2⟩

variable (hp : Proper g k) (hb : ∀ e, k e = 0 ↔ b (g e).1 ≠ b (g e).2)
    (hi : ∀ a f, Mixed b f a → 3 ≤ (inside g (block b a) ∩ changes g f).card)
include hp hb hi

theorem Shares.quartic (hs : Shares g k Z) : Quartic g := by
  have hd (v) : (star g v).card = 4 := by
    obtain ⟨p,ht,hh,_⟩ := hp v
    rw [← hh,card_image_of_injective _ ht,card_univ,Fintype.card_fin]
  refine ⟨hd,fun f hn => ?_⟩
  rw [← changes_bool]
  by_cases hm : ∃ a, Mixed b f a
  · obtain ⟨a,ha⟩ := hm
    have hh := (hi a f ha).trans (card_le_card inter_subset_right)
    have h : Even (changes g f).card := by
      have he : changes g f = border g (univ.filter fun v => f v) := by
        ext e
        simp [changes,mem_border]
      rw [he]
      exact quartic_border_even _ _ fun v _ => hd v
    obtain ⟨m,he⟩ := h
    omega
  refine le_trans (by decide : 4 ≤ 6) (hs.sixAcross.six ?_ hn)
  intro e he
  have hx := of_not_not (mt (hb e).mpr he)
  exact of_not_not fun hf => hm ⟨_,_,mem_block.mpr hx,_,mem_block.mpr rfl,hf⟩

omit hi in
private theorem mixed_side {f : V → Bool} (hn : PathSubtour.Nonconstant f)
    (hf : ∀ e, k e = 0 → f (g e).1 = f (g e).2) (a : Bool) : Mixed b f a := by
  have h (x : V) : ∃ y ∈ block b a, f x = f y := by
    by_cases hh : b x = a
    · exact ⟨_,mem_block.mpr hh,rfl⟩
    obtain ⟨e,hz,y,hy,he⟩ := across_zero hp hb x
    have ha : b y = a := (Bool.eq_not_of_ne hy).trans
      ((congrArg Bool.not (Bool.eq_not_of_ne hh)).trans (Bool.not_not _))
    refine ⟨_,mem_block.mpr ha,?_⟩
    have hh' := hf e hz
    rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rwa [h₁,h₂] at hh'
    rw [h₁,h₂] at hh'
    exact hh'.symm
  obtain ⟨x,y,hxy⟩ := hn
  obtain ⟨u,hu,hxu⟩ := h x
  obtain ⟨v,hv,hyv⟩ := h y
  exact ⟨_,hu,_,hv,by rwa [← hxu,← hyv]⟩

theorem eight_of_sides (hg : Quartic g) : EightExits g k := by
  intro j f hn hf
  have h (a : Bool) : 4 ≤ (inside g (block b a) ∩ changes g f).card := by
    have ht := hi a f (mixed_side hp hb hn (fun e he => hf e (true_iff.mpr (.inl he))) a)
    let S := (block b a).filter fun v => f v
    have he : inside g (block b a) ∩ changes g f = color (cut k j) false ∩ border g S := by
      ext e
      by_cases hc : e ∈ color (cut k j) false
      · have hx := of_not_not (mt (hb e).mpr (false_iff.mp hc).1)
        simp only [mem_inter,hc,true_and,mem_inside,mem_border,changes,mem_filter,S,
          mem_block,mem_univ,hx]
        by_cases h : b (g e).2 = a <;> simp [h]
      have hx : e ∈ color (cut k j) true := by
        rw [true_iff]
        exact of_not_not fun ha => hc (false_iff.mpr (not_or.mp ha))
      simp [hc,changes,hf _ hx]
    have hh : Even (inside g (block b a) ∩ changes g f).card := by
      rw [he]
      exact even_inter_border (even_color (hp.parity j) hg false) _
    obtain ⟨m,hm⟩ := hh
    omega
  have hd : Disjoint (inside g (block b true) ∩ changes g f)
      (inside g (block b false) ∩ changes g f) := by
    refine disjoint_left.mpr fun e ht hu => ?_
    have h₁ := mem_block.mp (mem_inside.mp (mem_inter.mp ht).1).1
    have h₂ := mem_block.mp (mem_inside.mp (mem_inter.mp hu).1).1
    simp [h₁] at h₂
  have ht := Nat.add_le_add (h true) (h false)
  rw [← card_union_of_disjoint hd] at ht
  exact ht.trans (card_le_card (union_subset inter_subset_right inter_subset_right))

theorem two_sides [Nonempty V] (hs : Shares g k Z)
    (hz : ∀ j, (color (cut k j) false ∩ Z).card ≤ 4) :
    Quartic g ∧ TwelveTurns g Z := by
  have hg := hs.quartic hp hb hi
  exact ⟨hg,hs.walks hg hp (eight_of_sides hp hb hi hg) hz⟩

open FactorSwap

theorem alternating_sides [Nonempty V]
    (hc : ∀ j, ∃ a : Bool, (block b a).Nonempty ∧
      Joins g (color (cut k j) false) (block b a) ∧
      ∀ S : Finset V, S.Nonempty → S ⊆ block b (!a) → Closed g (color (cut k j) false) S →
        6 + (edges k 0 ∩ Z).card ≤ S.card)
    (hz : ∀ j, (color (cut k j) false ∩ Z).card ≤ 4) :
    Quartic g ∧ TwelveTurns g Z :=
  two_sides hp hb hi (Shares.one_side hp hb hc) hz

#print axioms two_sides
#print axioms alternating_sides

end
end RailBridge.CubicLinks
