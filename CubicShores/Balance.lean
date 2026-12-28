import CubicShores.Reduce

/-!
# Each color on a small cut
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {c : E → Fin 3} {i : Fin 3} {e : E}

/-- The edges with one end in the shore. -/
def rim (X Y : Finset E) := (X \ Y) ∪ (Y \ X)

theorem mem_rim : e ∈ rim X Y ↔ (e ∈ X ∧ e ∉ Y) ∨ (e ∈ Y ∧ e ∉ X) := by
  simp [rim]

theorem rim_opp (hx : X ⊆ A) (hy : Y ⊆ A) : rim (A \ X) (A \ Y) = rim X Y := by
  rw [rim,diff_opp hx hy,diff_opp hy hx,union_comm]
  rfl

theorem rim_size (X Y : Finset E) : (rim X Y).card = width X Y := by
  unfold rim width
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1

omit [DecidableEq E] in
theorem Colors.distinct (hc : Colors A p c) (ha : e ∈ A) : Set.InjOn c ↑(p e) := by
  intro f hf g hg he
  exact (hc ha (c g)).unique ⟨hf,he⟩ ⟨hg,rfl⟩

theorem Side.count (hx : Side A p X) (hp : Stars A p 3) (hc : Colors A p c) (i : Fin 3) :
    (X.filter fun e => c e = i).card * 3 = X.card := by
  rw [hx.full hp]
  congr 1
  apply card_bij (fun e _ => p e)
  · exact fun e he => mem_image_of_mem p (mem_filter.mp he).1
  · intro a ha b hb h
    obtain ⟨ha,h₁⟩ := mem_filter.mp ha
    obtain ⟨hb,h₂⟩ := mem_filter.mp hb
    exact hc.distinct (hx.sub ha) (hp.self (hx.sub ha))
      (by rw [h]; exact hp.self (hx.sub hb)) (h₁.trans h₂.symm)
  intro s hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨b,⟨hb,hc⟩,_⟩ := hc (hx.sub ha) i
  exact ⟨b,mem_filter.mpr ⟨hx.closed ha hb,hc⟩,hp.eq (hx.sub ha) hb⟩

theorem color_difference (h : Cubic A p q) (hx : Side A p X) (hy : Side A q Y)
    (hc : Tait A p q c) (i : Fin 3) :
    ((X \ Y).filter fun e => c e = i).card * 3 + Y.card =
    ((Y \ X).filter fun e => c e = i).card * 3 + X.card := by
  have hp := hx.count h.left hc.1 i
  have hq := hy.count h.right hc.2 i
  have he (S T : Finset E) : (S \ T).filter (fun e => c e = i) =
      (S.filter fun e => c e = i) \ (T.filter fun e => c e = i) := by
    ext e
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [he,he]
  obtain ⟨h₁,h₂⟩ := side_count (X.filter fun e => c e = i) (Y.filter fun e => c e = i)
  omega

theorem color_three (h : Cubic A p q) (hx : Side A p X) (hy : Side A q Y)
    (hc : Tait A p q c) (hw : width X Y = 3) (i : Fin 3) :
    ((rim X Y).filter fun e => c e = i).card = 1 := by
  have he := color_difference h hx hy hc i
  obtain ⟨h₁,h₂⟩ := side_count X Y
  unfold rim
  rcases three_counts h hx hy hw with ⟨hs,ht⟩|⟨hs,ht⟩
  · rw [sdiff_eq_empty_iff_subset.mpr hs,union_empty]
    rw [sdiff_eq_empty_iff_subset.mpr hs,filter_empty,card_empty] at he
    rw [sdiff_eq_empty_iff_subset.mpr hs,card_empty] at h₂
    omega
  · rw [sdiff_eq_empty_iff_subset.mpr hs,empty_union]
    rw [sdiff_eq_empty_iff_subset.mpr hs,filter_empty,card_empty] at he
    rw [sdiff_eq_empty_iff_subset.mpr hs,card_empty] at h₁
    omega

theorem color_three_unique (h : Cubic A p q) (hx : Side A p X) (hy : Side A q Y)
    (hc : Tait A p q c) (hw : width X Y = 3) (i : Fin 3) :
    ∃! f, f ∈ rim X Y ∧ c f = i := by
  obtain ⟨f,hf⟩ := card_eq_one.mp (color_three h hx hy hc hw i)
  exact ⟨f,mem_filter.mp (hf.symm ▸ mem_singleton_self f),
    fun _ hh => mem_singleton.mp (hf ▸ mem_filter.mpr hh)⟩

theorem color_four (h : Cubic A p q) (hx : Side A p X) (hy : Side A q Y)
    (hc : Tait A p q c) (hw : width X Y = 4) (i : Fin 3)
    (hi : ∀ e ∈ rim X Y, c e = i) : 6 < X.card + Y.card := by
  have h₁ := four_counts h hx hy hw
  have hf : X \ Y ⊆ X.filter (fun e => c e = i) :=
    fun e he => mem_filter.mpr ⟨(mem_sdiff.mp he).1,hi e (mem_union_left _ he)⟩
  have ht := hx.count h.left hc.1 i
  have hg := card_le_card hf
  omega

theorem mono_large (h : Cubic A p q) (hx : Side A p X) (hy : Side A q Y)
    (hc : Tait A p q c) (hw : width X Y = 4) (i : Fin 3)
    (hi : ∀ e ∈ rim X Y, c e = i) : Four A p q X Y := by
  refine ⟨hx,hy,hw,color_four h hx hy hc hw i hi,?_⟩
  apply color_four h (hx.compl h.left) (hy.compl h.right) hc
    ((width_opp hx.sub hy.sub).trans hw) i
  rwa [rim_opp hx.sub hy.sub]

end CubicShores
