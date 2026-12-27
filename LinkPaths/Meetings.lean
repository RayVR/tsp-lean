import LinkPaths.Turns

/-!
# Two links at a common city

Each group has distinct colors on its links. The two links that
meet at each new city belong to a common group. A change of pair
along a segment gives a change of omitted color.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {J E V W A F : Type} [Fintype A] [DecidableEq E] [DecidableEq V] [DecidableEq W]
    {h : A → (V ⊕ W) × (V ⊕ W)} {l : A → F ⊕ E} {c : E → Fin 3}
    {G : J → Finset E} {X : W → Finset E}

theorem meeting_classes [DecidableEq F]
    (hc : ∀ j, Set.InjOn c (G j))
    (hd : ∀ i j, ∀ e ∈ G i, e ∈ G j → i = j)
    (hb : ∀ w, ∃ j, X w ⊆ G j)
    (ht : ∀ w, (X w).card = 2)
    (hs : ∀ w a, a ∈ star h (.inr w) → ∃ e ∈ X w, l a = .inr e)
    (he : ∀ w e, e ∈ X w →
      ((star h (.inr w)).filter fun a => l a = .inr e).card = 2)
    (hn : ∀ v w a, a ∈ star h (.inr v) → a ∈ star h (.inr w) → X v = X w → v = w) :
    ∃ z m, Turns h z m ∧
      ∀ w a, a ∈ star h (.inr w) → ∃ e ∈ X w, l a = .inr e ∧ z a = c e := by
  classical
  let z (a : A) := Sum.elim (fun _ => (0 : Fin 3)) c (l a)
  have hv (w) : Set.InjOn c (X w) := by
    obtain ⟨j,hj⟩ := hb w
    exact (hc j).mono hj
  have hm (w) : ∃ i : Fin 3, ((X w).image c)ᶜ = {i} := by
    apply card_eq_one.mp
    rw [card_compl,card_image_of_injOn (hv w),ht]
    decide
  choose m hm using hm
  have seen (w i) : i ∈ (X w).image c ↔ i ≠ m w := by
    have := mem_compl (s := (X w).image c) (a := i)
    rw [hm,mem_singleton] at this
    exact not_iff_not.mp (by simpa using this.symm)
  refine ⟨z,m,⟨?_,?_⟩,?_⟩
  · intro w i
    by_cases h₁ : i = m w
    · rw [if_pos h₁,card_eq_zero]
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨a,ha⟩
      obtain ⟨ha,hz⟩ := mem_filter.mp ha
      obtain ⟨e,he,hl⟩ := hs _ _ ha
      simp only [z,hl,Sum.elim_inr] at hz
      exact (seen _ _).mp (mem_image.mpr ⟨e,he,hz⟩) h₁
    obtain ⟨e,he',rfl⟩ := mem_image.mp ((seen w i).mpr h₁)
    rw [if_neg h₁,← he w e he']
    congr 1
    refine filter_congr fun a ha => ?_
    obtain ⟨f,hf,hl⟩ := hs _ _ ha
    simp [z,hl,(hv w).eq_iff hf he']
  · intro v w a ha ha' hm'
    apply hn v w a ha ha'
    obtain ⟨i,hi⟩ := hb v
    obtain ⟨j,hj⟩ := hb w
    obtain ⟨e,hev,hl⟩ := hs _ _ ha
    obtain ⟨d,hdw,hl'⟩ := hs _ _ ha'
    obtain rfl := Sum.inr.inj (hl.symm.trans hl')
    obtain rfl := hd _ _ _ (hi hev) (hj hdw)
    have eq : (X v).image c = (X w).image c := by ext; simp [seen,hm']
    apply eq_of_subset_of_card_le _ (by rw [ht,ht])
    intro e he
    obtain ⟨f,hf,heq⟩ := mem_image.mp (eq ▸ mem_image_of_mem c he : c e ∈ (X w).image c)
    exact (hc _ (hj hf) (hi he) heq) ▸ hf
  intro w a ha
  obtain ⟨e,he',hl⟩ := hs _ _ ha
  exact ⟨e,he',hl,by simp [z,hl]⟩

#print axioms meeting_classes

end
end RailBridge.SixBlock
