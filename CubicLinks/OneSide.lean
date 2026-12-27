import CubicLinks.Quotient

/-!
# A single cycle on one side of the matching

For each pair of internal colors choose a side on which it
forms one cycle. The choice can depend on the pair.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {b : V → Bool} {j : Fin 3}

open FactorSwap

private theorem one_side (hp : Proper g k) (hb : ∀ e, k e = 0 ↔ b (g e).1 ≠ b (g e).2)
    {a : Bool} (hs : (block b a).Nonempty)
    (hc : Joins g (color (cut k j) false) (block b a))
    (hl : ∀ S : Finset V, S.Nonempty → S ⊆ block b (!a) → Closed g (color (cut k j) false) S →
      6 + (edges k 0 ∩ Z).card ≤ S.card)
    (f : V → V) (hf : ∀ e ∈ color (cut k j) false, f (g e).1 = f (g e).2) :
    6 * ((univ.image f).card - 1) ≤ ((edges k 0 \ Z) ∩ changes g f).card := by
  obtain ⟨x,hx⟩ := hs
  have ht (y) (hy : b y = a) : f y = f x := by
    have he := hc y (mem_block.mpr hy) x hx (fun v => decide (f v = f x))
      (fun e hh => by simp only [hf e (mem_inter.mp hh).1])
    simpa using he
  let A := (univ.image f).erase (f x)
  let T (u : V) := univ.filter fun v => f v = u
  have ho (u) (hu : u ∈ A) : T u ⊆ block b (!a) := by
    intro v hv
    exact mem_block.mpr (Bool.eq_not_of_ne fun h =>
      (mem_erase.mp hu).1 ((mem_filter.mp hv).2.symm.trans (ht v h)))
  have hm (u) (hu : u ∈ A) : 6 + (edges k 0 ∩ Z).card ≤ (T u).card := by
    obtain ⟨v,_,hv⟩ := mem_image.mp (mem_erase.mp hu).2
    exact hl _ ⟨_,mem_filter.mpr ⟨mem_univ v,hv⟩⟩ (ho u hu)
      (fun e he => by simp [T,hf _ he])
  have hd : (A : Set V).PairwiseDisjoint T := by
    intro u _ v _ hn
    exact disjoint_left.mpr fun y hy hy' =>
      hn ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hy').2)
  choose w hw using across_zero hp hb
  have ha (v) (hv : v ∈ A.biUnion T) : b v ≠ a ∧ f v ≠ f x := by
    obtain ⟨u,hu,hh⟩ := mem_biUnion.mp hv
    have he : f v ≠ f x := (mem_filter.mp hh).2.symm ▸ (mem_erase.mp hu).1
    exact ⟨mt (ht v) he,he⟩
  have hi : (A.biUnion T).card ≤ (edges k 0 ∩ changes g f).card := by
    apply card_le_card_of_injOn w
    · intro v hv
      obtain ⟨hz,y,hy,he⟩ := hw v
      have hy' : b y = a := Bool.eq_not_of_ne hy |>.trans
        (congrArg Bool.not (Bool.eq_not_of_ne (ha v hv).1) |>.trans (Bool.not_not _))
      have hn : f v ≠ f y := by rw [ht _ hy']; exact (ha _ hv).2
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rcases he with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [h,h',hn,Ne.symm hn]
    intro u hu v hv he
    obtain ⟨_,r,hr,hs⟩ := hw u
    obtain ⟨_,s,ht,hi⟩ := hw v
    have hn : b u = b v :=
      (Bool.eq_not_of_ne (ha u hu).1).trans (Bool.eq_not_of_ne (ha v hv).1).symm
    rw [he] at hs
    rcases hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hi with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
    · exact h₁.symm.trans h₃
    · exact (hr ((congrArg b (h₂.symm.trans h₃)).trans hn.symm)).elim
    · exact (hr ((congrArg b (h₂.symm.trans h₃)).trans hn.symm)).elim
    · exact h₁.symm.trans h₃
  have hh := sum_le_sum (s := A) fun u hu => hm u hu
  rw [sum_const,smul_eq_mul,← card_biUnion hd] at hh
  have hw := (card_le_card (show edges k 0 ∩ changes g f ⊆
      ((edges k 0 \ Z) ∩ changes g f) ∪ (edges k 0 ∩ Z) by
        intro e he
        simp only [mem_union,mem_inter,mem_sdiff] at he ⊢
        tauto)).trans (card_union_le _ _)
  rw [← card_erase_of_mem (mem_image_of_mem f (mem_univ x))]
  change 6 * A.card ≤ _
  by_cases h : A.card = 0
  · simp [h]
  have he : (edges k 0 ∩ Z).card ≤ A.card * (edges k 0 ∩ Z).card :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
  rw [mul_add,mul_comm A.card 6] at hh
  omega

theorem Shares.one_side (hp : Proper g k) (hb : ∀ e, k e = 0 ↔ b (g e).1 ≠ b (g e).2)
    (hc : ∀ j, ∃ a : Bool, (block b a).Nonempty ∧
      Joins g (color (cut k j) false) (block b a) ∧
      ∀ S : Finset V, S.Nonempty → S ⊆ block b (!a) → Closed g (color (cut k j) false) S →
        6 + (edges k 0 ∩ Z).card ≤ S.card) :
    Shares g k Z := by
  apply Shares.of_six
  intro j f hf
  obtain ⟨_,hs,hj,hl⟩ := hc j
  exact CubicLinks.one_side hp hb hs hj hl f hf

#print axioms Shares.one_side

end
end RailBridge.CubicLinks
