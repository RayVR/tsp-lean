import CycleMidpoint.Arcs
import CycleMidpoint.LabelCount

/-!
# The cycle partition and its four criteria
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}

def evenScore (A : Finset E) : ℕ := if A.card % 2 = 0 then 1 else 0

def triangleScore (g : E → V × V) (r : V) (A : Finset E) : ℕ :=
  if A.card = 3 ∧ r ∉ vertices g A then 1 else 0

/-- The last criterion counts labels after removal of one cycle. -/
structure Best (g : E → V × V) (r : V) (P : Finset (Finset E)) : Prop extends Maximum g P where
  many : ∀ ⦃Q⦄, Maximum g Q → ∑ B ∈ Q, evenScore B ≤ ∑ B ∈ P, evenScore B
  few : ∀ ⦃Q⦄, Maximum g Q → (∑ B ∈ Q, evenScore B) = (∑ B ∈ P, evenScore B) →
    ∑ B ∈ P, triangleScore g r B ≤ ∑ B ∈ Q, triangleScore g r B
  cost : ∀ ⦃Q⦄, Maximum g Q → (∑ B ∈ Q, evenScore B) = (∑ B ∈ P, evenScore B) →
    (∑ B ∈ Q, triangleScore g r B) = (∑ B ∈ P, triangleScore g r B) →
    ∑ B ∈ P, labelCount g B ≤ ∑ B ∈ Q, labelCount g B

theorem exists_best (g : E → V × V) (r : V) : ∃ P, Best g r P := by
  classical
  have he : Packing g ∅ := by
    constructor <;> simp
  obtain ⟨P₀, hp₀, h₀⟩ := exists_max_image (univ.filter (Packing g)) card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have hm : Maximum g P₀ :=
    ⟨(mem_filter.mp hp₀).2, fun Q hQ => h₀ Q (mem_filter.mpr ⟨mem_univ _, hQ⟩)⟩
  let f := fun P : Finset (Finset E) => ∑ B ∈ P, evenScore B
  let t := fun P : Finset (Finset E) => ∑ B ∈ P, triangleScore g r B
  let s := fun P : Finset (Finset E) => ∑ B ∈ P, labelCount g B
  obtain ⟨P₁, hp₁, h₁⟩ := exists_max_image (univ.filter (Maximum g)) f
    ⟨P₀, mem_filter.mpr ⟨mem_univ _, hm⟩⟩
  let T := univ.filter (fun Q => Maximum g Q ∧ f Q = f P₁)
  obtain ⟨P₂, hp₂, h₂⟩ := exists_min_image T t
    ⟨P₁, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp₁).2, rfl⟩⟩
  obtain ⟨P, hp, h₃⟩ := exists_min_image (T.filter fun Q => t Q = t P₂) s
    ⟨P₂, mem_filter.mpr ⟨hp₂, rfl⟩⟩
  obtain ⟨hP, ht⟩ := mem_filter.mp hp
  obtain ⟨hM, hf⟩ := (mem_filter.mp hP).2
  refine ⟨P, hM, fun Q hQ => ?_, fun Q hQ heq => ?_, fun Q hQ heq heq' => ?_⟩
  · exact (h₁ Q (mem_filter.mpr ⟨mem_univ _, hQ⟩)).trans_eq hf.symm
  · exact ht.trans_le (h₂ Q (mem_filter.mpr ⟨mem_univ _, hQ, heq.trans hf⟩))
  · exact h₃ Q (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hQ, heq.trans hf⟩, heq'.trans ht⟩)


theorem Best.odd_contacts {r : V} (h : Best g r P) (ha : A ∈ P) (hb : B ∈ P)
    (hne : A ≠ B) (ho : A.card % 2 = 1) (ho' : B.card % 2 = 1) :
    (vertices g A ∩ vertices g B).card ≤ 1 := by
  by_contra! hc
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp hc
  obtain ⟨X, hx, ex, hxe⟩ := (h.circuit ha).even_arc (mem_inter.mp hv).1 (mem_inter.mp hw).1 ho
  obtain ⟨Y, hy, ey, hye⟩ := (h.circuit hb).even_arc (mem_inter.mp hv).2 (mem_inter.mp hw).2 ho'
  obtain ⟨Q, hQ, _, _, _, hchange⟩ := h.toMaximum.switch_arcs ha hb hne hvw hx hy ex ey
  have hc₁ : evenScore (X ∪ Y) = 1 := by
    rw [evenScore, card_union_of_disjoint (((h.separate ha hb hne).mono_left hx).mono_right hy)]
    simp [Nat.add_mod, hxe, hye]
  have hsum := hchange evenScore
  have ha₀ : evenScore A = 0 := by simp [evenScore, ho]
  have hb₀ : evenScore B = 0 := by simp [evenScore, ho']
  have := h.many hQ
  omega

variable {r : V}

def LongCycles (g : E → V × V) (r : V) : Prop :=
  ∀ ⦃A⦄, Circuit g A → r ∉ vertices g A → A.card % 2 = 0 → 6 < A.card

private theorem Best.long_arc_at_triangle (h : Best g r P) (hn : LongCycles g r)
    (ha : A ∈ P) (hb : B ∈ P) (hne : A ≠ B)
    (hc : A.card = 3) (hr : r ∉ vertices g A)
    (hv : v ∈ vertices g A) (hw : w ∈ vertices g A) (hvw : v ≠ w)
    {Y : Finset E} (hy : Y ⊆ B) (ey : Ends g Y v w) (hyr : r ∉ vertices g Y) :
    3 ≤ Y.card := by
  obtain ⟨X, hx, ex, he⟩ := (h.circuit ha).even_arc hv hw (by omega)
  have hx' := ex.rest hx (h.even ha)
  have h₁ := card_pos.mpr (ex.nonempty hvw)
  have h₂ := card_pos.mpr (hx'.nonempty hvw)
  have h₃ := card_sdiff_add_card_eq_card hx
  have h₄ := card_pos.mpr (ey.nonempty hvw)
  have score {Z : Finset E} (hz : Z ⊆ A) (ez : Ends g Z v w) (hc : Z.card = Y.card) :
      3 < Y.card := by
    obtain ⟨Q, hQ, hZ, _, _, _⟩ := h.toMaximum.switch_arcs ha hb hne hvw hz hy ez ey
    have hr' : r ∉ vertices g (Z ∪ Y) := by
      rw [vertices_union]
      exact fun h' => (mem_union.mp h').elim (fun h'' => hr (vertices_mono hz h'')) hyr
    have hu : (Z ∪ Y).card = 2 * Y.card := by
      rw [card_union_of_disjoint (((h.separate ha hb hne).mono_left hz).mono_right hy), hc, two_mul]
    have := hn (hQ.circuit hZ) hr' (by omega)
    omega
  by_contra! ht
  rcases (by omega : Y.card = 1 ∨ Y.card = 2) with ht'|ht'
  · have := score sdiff_subset hx' (by omega)
    omega
  · have := score hx ex (by omega)
    omega


omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem arc_scores {X Y : Finset E} (hd : Disjoint A B) (hx : X ⊆ A) (hy : Y ⊆ B)
    (hpar : A.card % 2 ≠ B.card % 2) :
    evenScore A + evenScore B =
      evenScore (X ∪ Y) + evenScore ((A \ X) ∪ (B \ Y)) := by
  have h₁ := card_sdiff_add_card_eq_card hx
  have h₂ := card_sdiff_add_card_eq_card hy
  simp only [evenScore, card_union_of_disjoint ((hd.mono_left hx).mono_right hy),
    card_union_of_disjoint ((hd.mono_left (sdiff_subset : A \ X ⊆ A)).mono_right
      (sdiff_subset : B \ Y ⊆ B))]
  split_ifs <;> omega

theorem Best.triangle_contacts (h : Best g r P) (hn : LongCycles g r)
    (ha : A ∈ P) (hb : B ∈ P) (hne : A ≠ B) (hc : A.card = 3) (hr : r ∉ vertices g A) :
    (vertices g A ∩ vertices g B).card ≤ 1 := by
  by_contra! hk
  have hpar : A.card % 2 ≠ B.card % 2 := by
    intro heq
    have := h.odd_contacts ha hb hne (by omega) (by omega)
    omega
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp hk
  obtain ⟨X, hx, ex⟩ := (h.circuit ha).arc (mem_inter.mp hv).1 (mem_inter.mp hw).1
  obtain ⟨Y, hy, ey⟩ := (h.circuit hb).arc (mem_inter.mp hv).2 (mem_inter.mp hw).2
  have ht {Z W : Finset E} (hz : Z ⊆ A) (hw' : W ⊆ B) (ez : Ends g Z v w)
      (ew : Ends g W v w) : triangleScore g r (Z ∪ W) = 0 := by
    rw [triangleScore, if_neg]
    rintro ⟨heq, hr'⟩
    have hW := h.long_arc_at_triangle hn ha hb hne hc hr (mem_inter.mp hv).1
      (mem_inter.mp hw).1 hvw hw' ew (fun hh => hr' (vertices_mono subset_union_right hh))
    have hZ := card_pos.mpr (ez.nonempty hvw)
    rw [card_union_of_disjoint (((h.separate ha hb hne).mono_left hz).mono_right hw')] at heq
    omega
  obtain ⟨Q, hQ, _, _, _, hchange⟩ := h.toMaximum.switch_arcs ha hb hne hvw hx hy ex ey
  have hp := hchange evenScore
  rw [arc_scores (h.separate ha hb hne) hx hy hpar] at hp
  have hf := h.few hQ (Nat.add_right_cancel hp)
  have ht' := hchange (triangleScore g r)
  rw [ht hx hy ex ey, ht sdiff_subset sdiff_subset (ex.rest hx (h.even ha))
    (ey.rest hy (h.even hb))] at ht'
  have hta : triangleScore g r A = 1 := by simp [triangleScore, hc, hr]
  omega

end CycleMidpoint
