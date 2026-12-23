import PairBase
import FourComplements

/-!
# Mixed vertices in an even coloring

If each color has a monochrome vertex, deletion of the mixed vertices disconnects the two sets.
If a color has no monochrome vertex, that color occurs only on the mixed vertices.
Its nonempty even graph needs four vertices if there are no triangles.
-/

namespace RailBridge.Paired
open Finset Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : E → Bool}

omit [Fintype V] [DecidableEq E] in
private theorem far_end {v : V} {e : E} (h : e ∈ star g v) :
    ∃ u, v ≠ u ∧ e ∈ star g u := by
  by_cases h₁ : (g e).1 = v
  · have h₂ : (g e).2 ≠ v := by simpa [Paired.star,h₁] using h
    exact ⟨(g e).2,Ne.symm h₂,by simp [Paired.star,h₁,Ne.symm h₂]⟩
  have h₂ : (g e).2 = v := by simpa [Paired.star,h₁] using h
  exact ⟨(g e).1,Ne.symm h₁,by simp [Paired.star,h₂,Ne.symm h₁]⟩

private theorem second_neighbor (hg : Quartic g)
    (hs : ∀ u v, u ≠ v → (star g u ∩ star g v).card ≤ 1)
    (he : Parity g z) {u v : V} {e : E}
    (huv : u ≠ v) (hu : e ∈ star g u) (hv : e ∈ star g v) :
    ∃ w, u ≠ w ∧ v ≠ w ∧ ∃ d, d ∈ star g u ∧ d ∈ star g w ∧ z d = z e := by
  let U := color z (z e) ∩ star g u
  have ht : Even U.card := by
    have h : border g {u} = star g u := by ext; simp [mem_border,Paired.star]
    simpa only [h,U] using even_inter_border (even_color he hg (z e)) {u}
  have hpos : 0 < U.card := card_pos.mpr ⟨e,mem_inter.mpr ⟨by simp [color],hu⟩⟩
  obtain ⟨k,hk⟩ := ht
  obtain ⟨d,hd,hne⟩ := exists_ne_of_one_lt_card (s := U) (by omega) e
  obtain ⟨hc,hdu⟩ := mem_inter.mp hd
  obtain ⟨w,huw,hdw⟩ := far_end hdu
  refine ⟨w,huw,?_,d,hdu,hdw,(mem_filter.mp hc).2⟩
  rintro rfl
  exact (not_lt.mpr (hs _ _ huv)) (Finset.one_lt_card.mpr
    ⟨d,mem_inter.mpr ⟨hdu,hdw⟩,e,mem_inter.mpr ⟨hu,hv⟩,hne⟩)

theorem mixed_count {k : ℕ} (hk : k ≤ 4) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ u v, u ≠ v → (star g u ∩ star g v).card ≤ 1)
    (ht : 3 < k → ∀ u v w, u ≠ v → u ≠ w → v ≠ w →
      (star g u ∩ star g v).Nonempty → (star g u ∩ star g w).Nonempty →
      Disjoint (star g v) (star g w))
    (hc : ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, Disjoint (star g a) (star g b)) → k ≤ (A ∪ B)ᶜ.card)
    (he : Parity g z) (hn : PathSubtour.Nonconstant z) :
    k ≤ (univ.filter fun v => ∃ e ∈ star g v, ∃ d ∈ star g v, z e ≠ z d).card := by
  let M (b : Bool) := univ.filter fun v => ∀ e ∈ star g v, z e = b
  let D := univ.filter fun v => ∃ e ∈ star g v, ∃ d ∈ star g v, z e ≠ z d
  by_cases h : ∀ b, (M b).Nonempty
  · have hd (a) (ha : a ∈ M false) (b) (hb : b ∈ M true) : Disjoint (star g a) (star g b) := by
      apply disjoint_left.mpr
      intro e hea heb
      exact Bool.false_ne_true (((mem_filter.mp ha).2 e hea).symm.trans ((mem_filter.mp hb).2 e heb))
    have hj : Disjoint (M false) (M true) := by
      apply disjoint_left.mpr
      intro a ha hb
      have hz := disjoint_self.mp (hd a ha a hb)
      have hq := hg.degree a
      simp [show star g a = ∅ from hz] at hq
    apply (hc _ _ (h false) (h true) hj hd).trans
    apply card_le_card
    intro v hv
    obtain ⟨e,he'⟩ := card_pos.mp (show 0 < (star g v).card by rw [hg.degree]; decide)
    have hne : v ∉ M (z e) := by
      cases z e
      · exact fun hh => mem_compl.mp hv (mem_union.mpr (.inl hh))
      · exact fun hh => mem_compl.mp hv (mem_union.mpr (.inr hh))
    simp only [M,mem_filter,mem_univ,true_and,not_forall] at hne
    obtain ⟨d,hde,hne⟩ := hne
    exact mem_filter.mpr ⟨mem_univ _,d,hde,e,he',hne⟩
  push_neg at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨i,j,hij⟩ := hn
  obtain ⟨e,heq⟩ : ∃ e, z e = b := by
    by_cases hi : z i = b
    · exact ⟨i,hi⟩
    exact ⟨j,by cases b <;> cases h1 : z i <;> cases h2 : z j <;> simp_all⟩
  have hd (v : V) (d : E) (hvd : d ∈ star g v) (hde : z d = z e) : v ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _,d,hvd,?_⟩
    by_contra! hh
    exact hb ⟨v,mem_filter.mpr ⟨mem_univ _,fun c hc' => ((hh c hc').symm.trans hde).trans heq⟩⟩
  let u := (g e).1
  let v := (g e).2
  have huv : u ≠ v := hl e
  have hu : e ∈ star g u := by simp [Paired.star,u,Ne.symm (hl e)]
  have hv : e ∈ star g v := by simp [Paired.star,v,hl e]
  obtain ⟨w,huw,hvw,d,hdu,hdw,hde⟩ := second_neighbor hg hs he huv hu hv
  by_cases h3 : k ≤ 3
  · have hc3 : ({u,v,w} : Finset V).card = 3 := by simp [huv,huw,hvw]
    apply h3.trans
    rw [← hc3]
    apply card_le_card
    exact insert_subset (hd u e hu rfl) (insert_subset (hd v e hv rfl)
      (singleton_subset_iff.mpr (hd w d hdw hde)))
  obtain ⟨t,hvt,hut,f,hfv,hft,hfe⟩ := second_neighbor hg hs he huv.symm hv hu
  have hwt : w ≠ t := by
    rintro rfl
    exact disjoint_left.mp (ht (by omega) u v w huv huw hvw ⟨e,mem_inter.mpr ⟨hu,hv⟩⟩
      ⟨d,mem_inter.mpr ⟨hdu,hdw⟩⟩) hfv hft
  have hc4 : ({u,v,w,t} : Finset V).card = 4 := by simp [huv,huw,hut,hvw,hvt,hwt]
  apply hk.trans
  rw [← hc4]
  apply card_le_card
  exact insert_subset (hd u e hu rfl) (insert_subset (hd v e hv rfl)
    (insert_subset (hd w d hdw hde) (singleton_subset_iff.mpr (hd t f hft hfe))))

theorem four_mixed (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ u v, u ≠ v → (star g u ∩ star g v).card ≤ 1)
    (ht : ∀ u v w, u ≠ v → u ≠ w → v ≠ w →
      (star g u ∩ star g v).Nonempty → (star g u ∩ star g w).Nonempty →
      Disjoint (star g v) (star g w))
    (hc : ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, Disjoint (star g a) (star g b)) → 4 ≤ (A ∪ B)ᶜ.card)
    (he : Parity g z) (hn : PathSubtour.Nonconstant z) :
    4 ≤ (univ.filter fun v => ∃ e ∈ star g v, ∃ d ∈ star g v, z e ≠ z d).card :=
  mixed_count le_rfl hg hl hs (fun _ => ht) hc he hn

#print axioms four_mixed

end RailBridge.Paired
