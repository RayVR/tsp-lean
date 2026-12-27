import LinkPaths.Reserve

/-!
# Assign the edges in reserve

The remaining colors of a group suffice for its reserved edges.
Groups have no edges in common.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E I J : Type} [Fintype E] [DecidableEq E] [DecidableEq I] [Fintype I]
    {g : E → V × V} {p : E → I} {D : Finset E}
    {A : J → Finset E} {R : Finset E}

omit [Fintype E] in
private theorem fill (T R : Finset E)
    (hs : T.card ≤ Fintype.card I) (hi : Set.InjOn p (T \ R : Finset E)) :
    ∃ q : E → I, (∀ e ∉ R, q e = p e) ∧ Set.InjOn q T := by
  classical
  let X := T \ R
  let Y := T ∩ R
  let Z := (X.image p)ᶜ
  have h : Fintype.card Y ≤ Fintype.card Z := by
    rw [Fintype.card_coe,Fintype.card_coe,card_compl]
    have hc : X.card + Y.card = T.card := card_sdiff_add_card_inter _ _
    have := card_image_le (s := X) (f := p)
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let q e := if he : e ∈ Y then (f ⟨e,he⟩).val else p e
  have same {e} (he : e ∉ R) : q e = p e := by simp [q,Y,he]
  have diff {e d} (he : e ∈ Y) (hd : d ∈ X) : q e ≠ q d := by
    rw [show q e = (f ⟨e,he⟩).val by simp [q,he],same (mem_sdiff.mp hd).2]
    intro hx
    exact mem_compl.mp (f ⟨e,he⟩).property (hx.symm ▸ mem_image_of_mem p hd)
  refine ⟨q,fun _ he => same he,?_⟩
  intro e he d hd heq
  by_cases h₁ : e ∈ R
  · have ey : e ∈ Y := mem_inter.mpr ⟨he,h₁⟩
    by_cases h₂ : d ∈ R
    · have dy : d ∈ Y := mem_inter.mpr ⟨hd,h₂⟩
      exact congrArg Subtype.val (f.injective (show f ⟨e,ey⟩ = f ⟨d,dy⟩ from
        Subtype.ext (by simpa [q,ey,dy] using heq)))
    exact (diff ey (mem_sdiff.mpr ⟨hd,h₂⟩) heq).elim
  by_cases h₂ : d ∈ R
  · exact (diff (mem_inter.mpr ⟨hd,h₂⟩) (mem_sdiff.mpr ⟨he,h₁⟩) heq.symm).elim
  rw [same h₁,same h₂] at heq
  exact hi (mem_sdiff.mpr ⟨he,h₁⟩) (mem_sdiff.mpr ⟨hd,h₂⟩) heq

theorem fill_groups
    (hp : ∀ i, Connected g (Rᶜ.filter fun e => p e = i))
    (hd : ∀ i j, ∀ e ∈ A i, e ∈ A j → i = j)
    (hs : ∀ j, (A j).card ≤ Fintype.card I)
    (hi : ∀ j, Set.InjOn p (A j \ R : Finset E)) :
    ∃ q : E → I, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      ∀ j, Set.InjOn q (A j) := by
  classical
  choose f hf hh using fun j => fill (A j) R (hs j) (hi j)
  let q (e : E) := if he : ∃ j, e ∈ A j then f he.choose e else p e
  have agree (j) (e) (he : e ∈ A j) : q e = f j e := by
    have h := show ∃ i, e ∈ A i from ⟨j,he⟩
    simp only [q,dif_pos h,hd _ j e h.choose_spec he]
  refine ⟨q,fun i => connected_mono (hp i) ?_,?_⟩
  · intro e he
    obtain ⟨hn,h⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [q]
    split
    · exact (hf _ e (mem_compl.mp hn)).trans h
    exact h
  intro j e he d hd h
  rw [agree j _ he,agree j _ hd] at h
  exact hh j he hd h

#print axioms fill_groups

end
end RailBridge.Precolor
