import CubicShores.Adjacent

/-!
# Complete a prescribed pair to a perfect matching

Name each vertex by its three edges. Apply Hall's theorem on the two
families of stars that remain after the choice of the two edges.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {a b d : E} {M : Finset E}

def Hits (A : Finset E) (p : E → Finset E) (M : Finset E) :=
  ∀ ⦃e⦄, e ∈ A → ∃! f, f ∈ p e ∧ f ∈ M

theorem Stars.hits (h : Stars A p 3) (ha : a ∈ M) (hb : b ∈ M)
    (hm : M ⊆ A) (hsize : M.card ≤ (A.image p).card)
    (hc : rest A p a b ⊆ M.image p) : Hits A p M := by
  have ht : A.image p ⊆ M.image p := by
    intro u hu
    by_cases hh : u ∈ ({p a,p b} : Finset (Finset E))
    · simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl
      · exact mem_image_of_mem p ha
      exact mem_image_of_mem p hb
    exact hc (mem_sdiff.mpr ⟨hu,hh⟩)
  have hi := card_image_iff.mp
    (le_antisymm (card_image_le (f := p) (s := M)) (hsize.trans (card_le_card ht)))
  intro e he
  obtain ⟨f,hf,hp⟩ := mem_image.mp (ht (mem_image_of_mem p he))
  refine ⟨f,⟨(h.fiber he (hm hf)).mp hp,hf⟩,?_⟩
  exact fun _ hg => hi hg.2 hf ((h.eq he hg.1).trans hp.symm)

theorem Cubic.prescribed (h : Cubic A p q) (ha : a ∈ A) (hb : b ∈ A)
    (hpa : p a ≠ p b) (hqa : q a ≠ q b) (hd : d ∈ p a) (hd' : d ∈ q b) :
    ∃ M, a ∈ M ∧ b ∈ M ∧ Hits A p M ∧ Hits A q M := by
  let L := rest A p a b
  let R := rest A q a b
  let N := fun u : ↥L => u.val.image q \ {q a,q b}
  have hne : d ≠ a := by
    rintro rfl
    exact hqa (h.right.eq hb hd')
  have hhall (S : Finset ↥L) : S.card ≤ (S.biUnion N).card := by
    let T := S.image Subtype.val
    have ht : T ⊆ L := by
      intro u hu
      obtain ⟨v,_,rfl⟩ := mem_image.mp hu
      exact v.property
    have hh := h.hall ha hb hpa hd hd' hne ht
    have he : T.card = S.card := card_image_of_injective _ Subtype.val_injective
    rw [he] at hh
    refine hh.trans (card_le_card ?_)
    intro v hv
    obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv
    obtain ⟨e,he',rfl⟩ := mem_image.mp hv₁
    obtain ⟨u,hu,he'⟩ := mem_biUnion.mp he'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_image_of_mem q he',hv₂⟩⟩
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hhall
  have hget (i : ↥L) : ∃ e ∈ A, p e = i.val ∧ q e = f i := by
    obtain ⟨e,he,hq⟩ := mem_image.mp (mem_sdiff.mp (hm i)).1
    have hh : i.val ∈ A.image p := (mem_sdiff.mp i.property).1
    obtain ⟨s,hs,heq⟩ := mem_image.mp hh
    rw [← heq] at he
    exact ⟨e,h.left.sub hs he,(h.left.eq hs he).trans heq,hq⟩
  choose g hg hp hq using hget
  have h₁ : L.card + 2 = (A.image p).card := rest_card ha hb hpa
  have h₂ : R.card + 2 = (A.image q).card := rest_card ha hb hqa
  have hlr : L.card = R.card := by
    have hx := h.left.total
    have hy := h.right.total
    omega
  have him : univ.image f = R := by
    refine eq_of_subset_of_card_le ?_ (le_of_eq ?_)
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨g i,hg i,hq i⟩,(mem_sdiff.mp (hm i)).2⟩
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_coe, hlr]
  let M := insert a (insert b (univ.image g))
  have hma : a ∈ M := mem_insert_self _ _
  have hmb : b ∈ M := mem_insert_of_mem (mem_insert_self _ _)
  have hx : M ⊆ A := by
    refine insert_subset ha (insert_subset hb ?_)
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact hg i
  have hsize : M.card ≤ L.card + 2 := by
    have hu := card_insert_le a (insert b (univ.image g))
    have hv := card_insert_le b (univ.image g)
    have hw := card_image_le (f := g) (s := univ)
    rw [card_univ, Fintype.card_coe] at hw
    unfold M
    omega
  have hgm (i : ↥L) : g i ∈ M :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  refine ⟨M,hma,hmb,h.left.hits hma hmb hx (hsize.trans h₁.le) ?_,
    h.right.hits hma hmb hx (hsize.trans (by rw [hlr,h₂])) ?_⟩
  · intro u hu
    exact mem_image.mpr ⟨g ⟨u,hu⟩,hgm _,hp _⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp (him.symm ▸ (hu : u ∈ R) : u ∈ univ.image f)
    exact mem_image.mpr ⟨g i,hgm i,hq i⟩

end CubicShores
