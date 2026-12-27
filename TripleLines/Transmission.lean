import TripleLines.Count

/-!
# An edge transmits one of the two values at a part

Each marked part has four edges to other parts in the three
colors. Two of these edges can change sides. Their color
determines the value that they transmit.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {k : E → Fin 4}
    {l : V → I} {T R J : Finset I} {H : Finset E}
variable {Y : Type} [DecidableEq Y] {a b : I → Y} {p : I → E → Y}

/-- On the boundary of a part there is either a common value
or one color for each of the two possible values. -/
def Transmits (g : E → V × V) (k : E → Fin 4) (H : Finset E) (l : V → I)
    (a b : I → Y) (p : I → E → Y) :=
  (∀ e ∈ H, p (l (g e).1) e = p (l (g e).2) e) ∧
  ∀ i, ∃ c d : Fin 4, ∀ e ∈ H, e ∈ border g (block l i) →
    (p i e = a i ∧ k e = c) ∨ (p i e = b i ∧ k e = d) ∨ (p i e = a i ∧ a i = b i)

def Marked (g : E → V × V) (k : E → Fin 4) (H : Finset E) (U : Finset V) :=
  Even U.card ∧ (border g U).card = 6 ∧ (H ∩ border g U).card = 4 ∧
    ∀ d, (edges k d ∩ border g U).card ≤ 2

omit [Fintype I] in
private theorem pay_at_part (ht : ∀ i ∈ T, Marked g k H (block l i))
    (ha : ∀ i, a i ≠ b i → i ∈ T) (h : Transmits g k H l a b p)
    (x : Y) (U : Finset I) (hu : ∀ i, (i ∈ U ↔ a i = x) ∨ (i ∈ U ↔ b i = x)) :
    (H ∩ border g (region l U)).card ≤ 2 * (switches T a b x).card := by
  choose c d hc using h.2
  let D i := if (i ∈ U ↔ a i = x) then d i else c i
  have trouble (i e) (he : e ∈ H) (hb : e ∈ border g (block l i))
      (hm : ¬ (i ∈ U ↔ p i e = x)) :
      i ∈ switches T a b x ∧ k e = D i := by
    have hi := hu i
    obtain h'|h'|h' := hc i e he hb
    · rw [h'.1] at hm
      have hn : ¬ (a i = x ↔ b i = x) := by tauto
      exact ⟨mem_filter.mpr ⟨ha i (fun h => hn (by rw [h])),hn⟩,h'.2.trans (if_neg hm).symm⟩
    · rw [h'.1] at hm
      have hn : ¬ (a i = x ↔ b i = x) := by tauto
      exact ⟨mem_filter.mpr ⟨ha i (fun h => hn (by rw [h])),hn⟩,h'.2.trans (if_pos (hi.resolve_right hm)).symm⟩
    rw [h'.1,h'.2] at hm
    rw [h'.2] at hi
    tauto
  let J (i : I) := edges k (D i) ∩ border g (block l i)
  have hs : H ∩ border g (region l U) ⊆ (switches T a b x).biUnion J := by
    intro e he
    obtain ⟨he,hb⟩ := mem_inter.mp he
    simp only [mem_border,mem_region] at hb
    have hne : l (g e).1 ≠ l (g e).2 := fun hh => hb (by rw [hh])
    by_cases hm : l (g e).1 ∈ U ↔ p (l (g e).1) e = x
    · rw [h.1 e he] at hm
      obtain ⟨hs,hk⟩ := trouble (l (g e).2) e he (by simp [hne]) (fun hh => hb (hm.trans hh.symm))
      exact mem_biUnion.mpr ⟨_,hs,mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hk⟩,by simp [hne]⟩⟩
    obtain ⟨hs,hk⟩ := trouble (l (g e).1) e he (by simp [hne.symm]) hm
    exact mem_biUnion.mpr ⟨_,hs,mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hk⟩,by simp [hne.symm]⟩⟩
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  exact (sum_le_sum (fun i hi => (ht i (mem_filter.mp hi).1).2.2.2 (D i))).trans_eq
    (by simp [mul_comm,switches])

theorem Transmits.crowded (h : Transmits g k H l a b p) (hw : CubicBound g H)
    (hl : Function.Surjective l)
    (ht : ∀ i ∈ T, Marked g k H (block l i)) (ha : ∀ i, a i ≠ b i → i ∈ T)
    (hm : 1 < (tips a b).card) (x : Y) (hx : x ∈ tips a b) :
    min 3 (Fintype.card I) ≤ (switches T a b x).card := by
  let R := univ.filter fun i => a i = x ∧ b i = x
  let W := switches T a b x
  have hd : Disjoint R W := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
    exact (mem_filter.mp hi').2 (iff_of_true h₁ h₂)
  have reach (i) (hi : a i = x ∨ b i = x) : (region l (R ∪ W)).Nonempty := by
    obtain ⟨v,hv⟩ := hl i
    refine ⟨v,mem_region.mpr (hv.symm ▸ ?_)⟩
    by_cases he : a i = b i
    · rw [he] at hi
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by rw [he]; tauto⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha i he,fun h =>
      he ((hi.elim id h.mpr).trans (hi.elim h.mp id).symm)⟩)
  refine three_switches (R := R) hw hl (fun i hi => ?_) hd ?_ ?_ ?_
  · have := ht i (mem_filter.mp hi).1
    exact ⟨this.2.1,this.2.2.1⟩
  · rcases mem_union.mp hx with h|h
    · obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact reach i (.inl hi)
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact reach i (.inr hi)
  · obtain ⟨y,hy,hne⟩ := exists_mem_ne hm x
    have hh (i) (hi : a i = y ∨ b i = y) : (region l R)ᶜ.Nonempty := by
      obtain ⟨v,hv⟩ := hl i
      refine ⟨v,mem_compl.mpr fun h => hne ?_⟩
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp (show i ∈ R by rw [← hv]; exact mem_region.mp h)
      exact hi.elim (fun h => h.symm.trans h₁) (fun h => h.symm.trans h₂)
    rcases mem_union.mp hy with h|h
    · obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact hh i (.inl hi)
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact hh i (.inr hi)
  intro S hs
  apply pay_at_part ht ha h x
  intro i
  have ht : i ∈ S → ¬ (a i = x ↔ b i = x) := fun hh => (mem_filter.mp (hs hh)).2
  simp only [R,mem_union,mem_filter,mem_univ,true_and]
  tauto

#print axioms Transmits.crowded

end
end RailBridge.PairRank
