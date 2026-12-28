import CubicShores.Stars

/-!
# A prescribed pair at the ends of one edge

For two disjoint edges with a common neighbor edge, the Hall test still
holds after deletion of their four ends.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {a b d : E}

theorem side_count (X Y : Finset E) :
    (X \ Y).card + (X ∩ Y).card = X.card ∧
    (Y \ X).card + (X ∩ Y).card = Y.card :=
  ⟨card_sdiff_add_card_inter X Y, by rw [inter_comm]; exact card_sdiff_add_card_inter Y X⟩

theorem width_eq (X Y : Finset E) :
    width X Y + 2 * (X ∩ Y).card = X.card + Y.card := by
  obtain ⟨h₁,h₂⟩ := side_count X Y
  unfold width
  omega

theorem Side.add_star (hx : Side A p X) (hp : Stars A p 3) (ha : a ∈ A) :
    Side A p (X ∪ p a) := by
  refine ⟨union_subset hx.sub (hp.sub ha), ?_⟩
  intro e he
  rcases mem_union.mp he with h|h
  · exact (hx.closed h).trans subset_union_left
  · rw [hp.eq ha h]
    exact subset_union_right

omit [DecidableEq E] in
theorem Side.missing (hx : Side A p X) {n : ℕ} (hp : Stars A p n)
    (ha : a ∈ A) (hna : a ∉ X) : Disjoint X (p a) := by
  exact disjoint_left.mpr fun e he h =>
    hna (hx.closed he (by rw [hp.eq ha h]; exact hp.self ha))

theorem Cubic.two_ends (h : Cubic A p q) (hu : Side A p U) (hw : Side A q W)
    (ha : a ∈ A) (hb : b ∈ A) (hna : a ∉ U) (hnb : b ∉ U)
    (hpb : b ∉ p a) (hd : d ∈ p a) (hne : d ≠ a)
    (haw : a ∈ W) (hdw : d ∈ W) (huw : U ⊆ W) :
    U.card + 4 ≤ W.card := by
  have hdis := hu.missing h.left ha hna
  have h₁ : (U ∪ p a).card = U.card + 3 := by
    rw [card_union_of_disjoint hdis,h.left.size ha]
  have h₂ : (U ∪ {a,d}) ⊆ (U ∪ p a) ∩ W := by
    apply subset_inter
    · exact union_subset_union (Subset.refl _) (insert_subset (h.left.self ha) (singleton_subset_iff.mpr hd))
    · exact union_subset huw (insert_subset haw (singleton_subset_iff.mpr hdw))
  have h₃ : (U ∪ {a,d}).card = U.card + 2 := by
    rw [card_union_of_disjoint (Disjoint.mono_right (insert_subset (h.left.self ha)
      (singleton_subset_iff.mpr hd)) hdis)]
    simp [Ne.symm hne]
  have hproper : Proper A (U ∪ p a) W := by
    refine ⟨Or.inl ⟨a,mem_union_right _ (h.left.self ha)⟩,Or.inl ?_⟩
    intro heq
    exact (mem_union.mp (heq.symm ▸ hb : b ∈ U ∪ p a)).elim hnb hpb
  have hcut := h.cut (hu.add_star h.left ha) hw hproper
  have hk := card_le_card h₂
  have hw' := width_eq (U ∪ p a) W
  omega

def rest (A : Finset E) (p : E → Finset E) (a b : E) :=
  A.image p \ {p a,p b}

theorem rest_card (ha : a ∈ A) (hb : b ∈ A)
    (hab : p a ≠ p b) : (rest A p a b).card + 2 = (A.image p).card := by
  have hs : ({p a,p b} : Finset (Finset E)) ⊆ A.image p :=
    insert_subset (mem_image_of_mem _ ha) (singleton_subset_iff.mpr (mem_image_of_mem _ hb))
  simpa [rest,hab] using card_sdiff_add_card_eq_card hs

theorem Cubic.hall (h : Cubic A p q) (ha : a ∈ A) (hb : b ∈ A)
    (hpa : p a ≠ p b) (hd : d ∈ p a) (hd' : d ∈ q b) (hne : d ≠ a)
    {L : Finset (Finset E)} (hl : L ⊆ rest A p a b) :
    L.card ≤ (((L.biUnion id).image q) \ {q a,q b}).card := by
  let U := L.biUnion id
  let R := U.image q
  let W := R.biUnion id
  obtain ⟨hu,hu'⟩ : Side A p U ∧ U.card = L.card * 3 :=
    h.left.family (hl.trans sdiff_subset)
  obtain ⟨hw,hw'⟩ : Side A q W ∧ W.card = R.card * 3 :=
    h.right.family (image_mono q hu.sub)
  have hmem {x} (hx : x ∈ U) : p x ∈ rest A p a b := by
    obtain ⟨s,hs,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_sdiff.mp (hl hs)).1
    rw [h.left.eq he hx']
    exact hl hs
  have hna : a ∉ U := fun h' => (mem_sdiff.mp (hmem h')).2 (by simp)
  have hnb : b ∉ U := fun h' => (mem_sdiff.mp (hmem h')).2 (by simp)
  have huw : U ⊆ W := fun e he => mem_biUnion.mpr
    ⟨q e,mem_image_of_mem q he,h.right.self (hu.sub he)⟩
  change L.card ≤ (R \ {q a,q b}).card
  by_cases hem : U.Nonempty
  · have hproper : Proper A U W := ⟨Or.inl hem,Or.inl fun hh => hna (hh.symm ▸ ha)⟩
    have hc := h.cut hu hw hproper
    have hw'' := width_eq U W
    rw [inter_eq_left.mpr huw] at hw''
    by_cases both : q a ∈ R ∧ q b ∈ R
    · have haw : a ∈ W := mem_biUnion.mpr ⟨q a,both.1,h.right.self ha⟩
      have hdw : d ∈ W := mem_biUnion.mpr ⟨q b,both.2,hd'⟩
      have hg := h.two_ends hu hw ha hb hna hnb
        (fun hh => hpa (h.left.eq ha hh).symm) hd hne haw hdw huw
      have hle : (R ∩ {q a,q b}).card ≤ 2 :=
        (card_le_card inter_subset_right).trans (card_insert_le _ _ |>.trans (by simp))
      have hh := card_sdiff_add_card_inter R {q a,q b}
      omega
    · have hle : (R ∩ {q a,q b}).card ≤ 1 := by
        rcases not_and_or.mp both with hn|hn
        · apply (card_le_card (t := {q b}) ?_).trans (by simp)
          intro i hi
          simp only [mem_inter,mem_insert,mem_singleton] at hi
          exact mem_singleton.mpr (hi.2.resolve_left fun he => hn (he ▸ hi.1))
        · apply (card_le_card (t := {q a}) ?_).trans (by simp)
          intro i hi
          simp only [mem_inter,mem_insert,mem_singleton] at hi
          exact mem_singleton.mpr (hi.2.resolve_right fun he => hn (he ▸ hi.1))
      have hh := card_sdiff_add_card_inter R {q a,q b}
      omega
  · have hc : U.card = 0 := by simpa using not_nonempty_iff_eq_empty.mp hem
    omega

end CubicShores
