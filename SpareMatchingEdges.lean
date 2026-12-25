import TwoSpareEdges
import TriangleEnds

/-!
# Connections between the cycles outside one perfect matching

Delete up to two specified labels from the matching.
Two disjoint subsets of the remaining labels still connect the cycles.
Either subset suffices to repair the odd edges for each choice of sides.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3 * k) → Finset I}

/-- Each of two disjoint sets connects the cycles without any label of the specified set. -/
theorem matching_connections
    (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (j : Fin (3 * k)) (B : Finset I) (hB : B.card ≤ 2) :
    ∃ T : Bool → Finset I, Disjoint (T false) (T true) ∧ (∀ b, T b ⊆ D j \ B) ∧
      ∀ b (f : I × Bool → Bool), (∀ p, f (R p) = f p) →
        (∀ i, i ∉ D j ∨ i ∈ T b → f (i,false) = f (i,true)) → ∀ p q, f p = f q := by
  let link : I → I ⊕ (I × Bool) := Sum.inl
  let g : I ⊕ (I × Bool) → (I × Bool) × (I × Bool) :=
    Sum.elim (fun i => ((i,false),(i,true))) (fun p => (p,R p))
  let K := ((D j).image link)ᶜ
  have h4 (f : I × Bool → Bool) (hn : PathSubtour.Nonconstant f)
      (hf : ∀ e ∈ K, f (g e).1 = f (g e).2) :
      4 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card := by
    have hr (p) : f (R p) = f p := (hf (Sum.inr p) (by simp [K,link])).symm
    have hm (i) (hi : f (i,false) ≠ f (i,true)) : i ∈ D j := by
      by_contra h
      exact hi (hf (link i) (by simp [K,link,h]))
    have hs := four_separated hd hfreq f hr (h3 f hr hn) j hm
    rw [← card_image_of_injective _ (show Function.Injective link from Sum.inl_injective)] at hs
    refine hs.trans (card_le_card ?_)
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  obtain ⟨X,Y,hd',hX,hY,hx,hy⟩ := two_spare_edges
    (show (B.image link).card ≤ 2 from card_image_le.trans hB) h4
  let W (b : Bool) := if b then Y else X
  have sub (b) : W b ⊆ Kᶜ \ B.image link := by cases b; exact hX; exact hY
  have conn (b) : Connected g (K ∪ W b) := by cases b; exact hx; exact hy
  let T (b : Bool) := univ.filter fun i => link i ∈ W b
  refine ⟨T,?_,?_,?_⟩
  · rw [disjoint_left]
    exact fun _ h₁ h₂ => disjoint_left.mp hd' (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  · intro b i hi
    have h := sub b (mem_filter.mp hi).2
    simpa [K,link] using h
  intro b f hf he
  apply conn b f
  rintro (i|p) h
  · apply he
    rcases mem_union.mp h with h|h
    · exact .inl (by simpa [K,link] using h)
    exact .inr (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (hf p).symm

omit [Nonempty I] in
/-- Each selected label needs just one repair at its inactive end. -/
theorem repair_at_heads (htri : ∀ p, R (R (R p)) = p)
    {M T : Finset I} (hd : Matching R M)
    (ht : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      (∀ i, i ∉ M ∨ i ∈ T → f (i,false) = f (i,true)) → ∀ p q, f p = f q)
    (o : I → Bool) (H : Finset (I × Bool))
    (hh : ∀ i ∈ T, (i,!(o i)) ∈ H ∨ R (R (i,!(o i))) ∈ H) :
    Connected (edge R) ((univ.filter fun p => oddBit R M o p = true) ∪ H) := by
  let A := T.image fun i => (i,!(o i))
  refine connected_of_choice (A := A) (B := M) htri hd ?_ H ?_ o ?_
  · intro f hf hr
    apply ht f
    · intro p
      exact (hf (R p)).trans ((congrArg f (mark_rotate htri hd p)).trans (hf p).symm)
    intro i hi
    rcases hi with h|h
    · exact hr (i,false) (.inl h)
    have h' := hr (i,!(o i)) (.inr (mem_image_of_mem _ h))
    cases ho : o i <;> simp [ho] at h'
    · exact h'.symm
    exact h'
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hh i hi
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact .inl (Bool.not_not _)

#print axioms matching_connections
#print axioms repair_at_heads

end
end CutParityLaw.Triangles
