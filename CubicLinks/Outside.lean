import CubicLinks.Cuts

/-!
# Cuts that miss the factor with the matching

A nonconstant cut that misses the matching splits a block.
It must split a second block unless its two values occur on D.
The second block gives two more edges of each other color.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {D : Finset V} {j : Fin 3} {i : I} {e : E} {a : Fin 4}

variable {f : V → Bool} {r : Fin 3}

omit [Fintype I] in
private theorem mixed_at (h : Blocks g k l) (hf : ∀ e, k e = 0 → f (g e).1 = f (g e).2)
    (he : f (g e).1 ≠ f (g e).2) : Mixed l f (l (g e).1) := by
  have hm : l (g e).2 = l (g e).1 :=
    (of_not_not (mt (h.link e).mpr (mt (hf e) he))).symm
  exact ⟨_,mem_block.mpr rfl,_,mem_block.mpr hm,he⟩

omit [Fintype I] in
theorem Outside.width (ho : Outside g l D) (h : Blocks g k l) (hg : Connected g univ)
    (hr : r ≠ j) (hn : PathSubtour.Nonconstant f)
    (hf : ∀ e ∈ color (cut k j) true, f (g e).1 = f (g e).2) :
    4 ≤ (edges k r.succ ∩ changes g f).card +
      ∑ v ∈ univ.filter (fun v => f v), if v ∈ D then 2 else 0 := by
  obtain ⟨x,y,hxy⟩ := hn
  have he : ∃ e, f (g e).1 ≠ f (g e).2 := by
    by_contra! he
    exact hxy (hg f (fun e _ => he e) _ _)
  have h₀ (e) (he : k e = 0) := hf e (true_iff.mpr (.inl he))
  have h₁ (e) (he : k e = j.succ) := hf e (true_iff.mpr (.inr he))
  obtain ⟨a,ha⟩ := he
  let i := l (g a).1
  let L := edges k r.succ ∩ changes g f
  have hi : 2 ≤ (L ∩ inside g (block l i)).card := (mixed_at h h₀ ha).twice h h₁ hr
  by_cases hn : ∃ v ∈ D, f v = true
  · obtain ⟨v,hv,ht⟩ := hn
    have hw := hi.trans (card_le_card inter_subset_left)
    have hm := single_le_sum (s := univ.filter fun u => f u)
      (f := fun u => if u ∈ D then 2 else (0 : ℕ)) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨mem_univ v,ht⟩)
    simp only [hv,if_true] at hm
    exact Nat.add_le_add hw hm
  have hD (u) (hu : u ∈ D) : f u = false :=
    Bool.eq_false_iff.mpr (fun he => hn ⟨u,hu,he⟩)
  have hu : ∃ e ∉ inside g (block l i), f (g e).1 ≠ f (g e).2 := by
    by_contra hnone
    apply hxy
    apply ho i f _ (fun u hu v hv => (hD u hu).trans (hD v hv).symm)
    intro e hh
    exact of_not_not fun hx => hnone ⟨e,hh,hx⟩
  obtain ⟨b,hb,hb'⟩ := hu
  let t := l (g b).1
  have ht : 2 ≤ (L ∩ inside g (block l t)).card := (mixed_at h h₀ hb').twice h h₁ hr
  have hne : t ≠ i := by
    intro he
    have hm := of_not_not (mt (h.link b).mpr (mt (h₀ b) hb'))
    exact hb (mem_inside.mpr ⟨mem_block.mpr he,mem_block.mpr (hm.symm.trans he)⟩)
  have hd : Disjoint (L ∩ inside g (block l i)) (L ∩ inside g (block l t)) := by
    refine disjoint_left.mpr fun e ha hb => hne ?_
    exact (mem_block.mp (mem_inside.mp (mem_inter.mp hb).2).1).symm.trans
      (mem_block.mp (mem_inside.mp (mem_inter.mp ha).2).1)
  have hs := Nat.add_le_add hi ht
  rw [← card_union_of_disjoint hd] at hs
  exact (hs.trans (card_le_card (union_subset inter_subset_left inter_subset_left))).trans
    (Nat.le_add_right _ _)

#print axioms Outside.width

end
end RailBridge.CubicLinks
