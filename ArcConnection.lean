import TourPermutation
import Mathlib.Data.Finset.Prod

namespace TourDecomposition

open Finset

variable {V : Type*} [DecidableEq V]

/-- The colors at the two endpoints are equal for each arc. -/
def respects (G : Finset (V × V)) (f : V → Bool) : Prop :=
  ∀ e ∈ G, f e.1 = f e.2

/-- A connected arc set permits only constant Boolean colorings. -/
def connected (G : Finset (V × V)) : Prop :=
  ∀ f : V → Bool, respects G f → ∀ i j, f i = f j

/-- A live arc set connects the cluster to its boundary. -/
def live (C B : Finset V) (G : Finset (V × V)) : Prop :=
  ∀ f : V → Bool, respects G f → ∀ b : Bool,
    (∀ u ∈ B, f u = b) → ∀ u ∈ C, f u = b

/-- The signature records the boundary pairs that agree in all applicable colorings. -/
noncomputable def signature (B : Finset V) (G : Finset (V × V)) : Finset (V × V) :=
  by
    classical
    exact (B ×ˢ B).filter fun e => ∀ f : V → Bool, respects G f → f e.1 = f e.2

omit [DecidableEq V] in
theorem mem_signature {B : Finset V} {G : Finset (V × V)} {u v : V} :
    (u,v) ∈ signature B G ↔ u ∈ B ∧ v ∈ B ∧
      ∀ f : V → Bool, respects G f → f u = f v := by
  classical
  simp only [signature,mem_filter,mem_product]
  tauto

private theorem respects_mono {G H : Finset (V × V)} {f : V → Bool}
    (h : respects (G ∪ H) f) : respects G f ∧ respects H f :=
  ⟨fun e he => h e (mem_union_left _ he),fun e he => h e (mem_union_right _ he)⟩

/-- Connectivity of the union makes the cluster live when all outer endpoints use the boundary. -/
theorem live_of_connected {G H : Finset (V × V)} {C B : Finset V}
    (hc : connected (G ∪ H))
    (hB : B.Nonempty)
    (hG : ∀ e ∈ G, (e.1 ∈ C ∨ e.1 ∈ B) ∧ (e.2 ∈ C ∨ e.2 ∈ B))
    (hH : ∀ e ∈ H, (e.1 ∉ C ∨ e.1 ∈ B) ∧ (e.2 ∉ C ∨ e.2 ∈ B)) :
    live C B G := by
  intro f hf b hb u hu
  let g := fun v => if v ∈ C then f v else b
  have hgG : respects G g := by
    intro e he
    have heq := hf e he
    obtain ⟨h₁,h₂⟩ := hG e he
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · simp [g,h₁,h₂,heq]
    · by_cases hc₂ : e.2 ∈ C
      · simp [g,h₁,hc₂,heq]
      · simp [g,h₁,hc₂,hb _ h₂,heq]
    · by_cases hc₁ : e.1 ∈ C
      · simp [g,hc₁,h₂,heq]
      · rw [show g e.1 = b by simp [g,hc₁],show g e.2 = f e.2 by simp [g,h₂],
          ← heq,hb _ h₁]
    · by_cases hc₁ : e.1 ∈ C <;> by_cases hc₂ : e.2 ∈ C <;>
        simp [g,hc₁,hc₂,hb _ h₁,hb _ h₂]
  have hgH : respects H g := by
    intro e he
    obtain ⟨h₁,h₂⟩ := hH e he
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · simp [g,h₁,h₂]
    · by_cases hc₂ : e.2 ∈ C <;> simp [g,h₁,hc₂,hb _ h₂]
    · by_cases hc₁ : e.1 ∈ C <;> simp [g,hc₁,h₂,hb _ h₁]
    · by_cases hc₁ : e.1 ∈ C <;> by_cases hc₂ : e.2 ∈ C <;>
        simp [g,hc₁,hc₂,hb _ h₁,hb _ h₂]
  obtain ⟨w,hw⟩ := hB
  have hgw : g w = b := by by_cases h : w ∈ C <;> simp [g,h,hb w hw]
  have h := hc g (fun e he => (mem_union.mp he).elim (hgG e) (hgH e)) u w
  simpa [g,hu,hgw] using h

private def sameComponent (G : Finset (V × V)) (u v : V) : Prop :=
  ∀ f : V → Bool, respects G f → f u = f v

omit [DecidableEq V] in
private theorem sameComponent_refl (G : Finset (V × V)) (u : V) :
    sameComponent G u u := fun _ _ => rfl

omit [DecidableEq V] in
private theorem sameComponent_symm {G : Finset (V × V)} {u v : V}
    (h : sameComponent G u v) : sameComponent G v u :=
  fun f hf => (h f hf).symm

omit [DecidableEq V] in
private theorem sameComponent_trans {G : Finset (V × V)} {u v w : V}
    (h₁ : sameComponent G u v) (h₂ : sameComponent G v w) :
    sameComponent G u w :=
  fun f hf => (h₁ f hf).trans (h₂ f hf)

omit [DecidableEq V] in
private theorem sameComponent_edge {G : Finset (V × V)} {e : V × V} (he : e ∈ G) :
    sameComponent G e.1 e.2 :=
  fun _ hf => hf e he

private noncomputable def extension (G : Finset (V × V)) (B : Finset V)
    (f : V → Bool) (v : V) : Bool :=
  by
    classical
    exact if ∃ b ∈ B, f b = true ∧ sameComponent G v b then true else false

omit [DecidableEq V] in
private theorem extension_eq_true {G : Finset (V × V)} {B : Finset V}
    {f : V → Bool} {v : V} :
    extension G B f v = true ↔
      ∃ b ∈ B, f b = true ∧ sameComponent G v b := by
  classical
  simp [extension]

omit [DecidableEq V] in
private theorem extension_respects (G : Finset (V × V)) (B : Finset V)
    (f : V → Bool) : respects G (extension G B f) := by
  intro e he
  apply Bool.eq_iff_iff.mpr
  simp only [extension_eq_true]
  constructor
  · rintro ⟨b,hb,hfb,hc⟩
    exact ⟨b,hb,hfb,sameComponent_trans
      (sameComponent_symm (sameComponent_edge he)) hc⟩
  · rintro ⟨b,hb,hfb,hc⟩
    exact ⟨b,hb,hfb,sameComponent_trans (sameComponent_edge he) hc⟩

omit [DecidableEq V] in
private theorem extension_boundary {G G' : Finset (V × V)} {B : Finset V}
    {f : V → Bool} (hf : respects G' f) (hs : signature B G = signature B G')
    {b : V} (hb : b ∈ B) :
    extension G B f b = f b := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro he
    obtain ⟨w,hw,hfw,hc⟩ := extension_eq_true.mp he
    have hm : (b,w) ∈ signature B G :=
      mem_signature.mpr ⟨hb,hw,hc⟩
    have := (mem_signature.mp (hs ▸ hm)).2.2 f hf
    simpa [hfw] using this
  · intro hb'
    exact extension_eq_true.mpr
      ⟨b,hb,hb',sameComponent_refl G b⟩

/-- A live replacement with the same boundary signature keeps connectivity of the union. -/
theorem replace_connected {G G' H : Finset (V × V)} {C B : Finset V}
    (hc : connected (G ∪ H))
    (hl : live C B G')
    (hs : signature B G = signature B G')
    (hB : B.Nonempty)
    (hG : ∀ e ∈ G, (e.1 ∈ C ∨ e.1 ∈ B) ∧ (e.2 ∈ C ∨ e.2 ∈ B))
    (hH : ∀ e ∈ H, (e.1 ∉ C ∨ e.1 ∈ B) ∧ (e.2 ∉ C ∨ e.2 ∈ B)) :
    connected (G' ∪ H) := by
  intro f hf i j
  obtain ⟨hfG',hfH⟩ := respects_mono hf
  let q := extension G B f
  let g := fun v => if v ∈ C then q v else f v
  have hqB (v : V) (hv : v ∈ B) : q v = f v :=
    extension_boundary hfG' hs hv
  have hgG : respects G g := by
    intro e he
    have hq := extension_respects G B f e he
    obtain ⟨h₁,h₂⟩ := hG e he
    have h₁' : g e.1 = q e.1 := by
      by_cases h : e.1 ∈ C
      · simp [g,h]
      · rw [show g e.1 = f e.1 by simp [g,h]]
        exact (hqB _ (h₁.resolve_left h)).symm
    have h₂' : g e.2 = q e.2 := by
      by_cases h : e.2 ∈ C
      · simp [g,h]
      · rw [show g e.2 = f e.2 by simp [g,h]]
        exact (hqB _ (h₂.resolve_left h)).symm
    rw [h₁',h₂']
    exact hq
  have hgH : respects H g := by
    intro e he
    have heq := hfH e he
    obtain ⟨h₁,h₂⟩ := hH e he
    have h₁' : g e.1 = f e.1 := by
      by_cases h : e.1 ∈ C
      · rw [show g e.1 = q e.1 by simp [g,h]]
        exact hqB _ (h₁.resolve_left (not_not.mpr h))
      · simp [g,h]
    have h₂' : g e.2 = f e.2 := by
      by_cases h : e.2 ∈ C
      · rw [show g e.2 = q e.2 by simp [g,h]]
        exact hqB _ (h₂.resolve_left (not_not.mpr h))
      · simp [g,h]
    rw [h₁',h₂']
    exact heq
  have hgc : connected (G ∪ H) :=
    hc
  have hg : respects (G ∪ H) g :=
    fun e he => (mem_union.mp he).elim (hgG e) (hgH e)
  obtain ⟨w,hw⟩ := hB
  have hfb : ∀ u ∈ B, f u = f w := by
    intro u hu
    rw [← hqB u hu,← hqB w hw]
    have he := hgc g hg u w
    by_cases huC : u ∈ C <;> by_cases hwC : w ∈ C <;>
      simpa [g,huC,hwC,hqB u hu,hqB w hw] using he
  have hfw : ∀ v, f v = f w := by
    intro v
    by_cases hv : v ∈ C
    · exact hl f hfG' (f w) hfb v hv
    · have he := hgc g hg v w
      by_cases hwC : w ∈ C
      · rw [show g v = f v by simp [g,hv],
          show g w = q w by simp [g,hwC],hqB w hw] at he
        exact he
      · simpa [g,hv,hwC] using he
  exact (hfw i).trans (hfw j).symm

private noncomputable def indexClass (G : Finset (V × V)) (B : Finset V)
    (u : ↥B) : Finset (Fin (Fintype.card ↥B)) :=
  by
    classical
    let e := Fintype.equivFin ↥B
    exact univ.filter fun i => sameComponent G u (e.symm i)

omit [DecidableEq V] in
private theorem mem_indexClass {G : Finset (V × V)} {B : Finset V}
    {u : ↥B} {i : Fin (Fintype.card ↥B)} :
    i ∈ indexClass G B u ↔
      sameComponent G u ((Fintype.equivFin ↥B).symm i) := by
  classical
  simp [indexClass]

omit [DecidableEq V] in
private theorem indexClass_nonempty (G : Finset (V × V)) (B : Finset V)
    (u : ↥B) : (indexClass G B u).Nonempty :=
  ⟨Fintype.equivFin ↥B u,mem_indexClass.mpr (by
    simpa using sameComponent_refl G u)⟩

private noncomputable def representative (G : Finset (V × V)) (B : Finset V)
    (u : ↥B) : ↥B :=
  (Fintype.equivFin ↥B).symm
    ((indexClass G B u).min' (indexClass_nonempty G B u))

omit [DecidableEq V] in
private theorem representative_mem_class (G : Finset (V × V)) (B : Finset V)
    (u : ↥B) :
    sameComponent G u (representative G B u) := by
  apply mem_indexClass.mp
  exact min'_mem _ _

omit [DecidableEq V] in
private theorem indexClass_eq {G : Finset (V × V)} {B : Finset V}
    {u v : ↥B} (h : sameComponent G u v) :
    indexClass G B u = indexClass G B v := by
  ext i
  simp only [mem_indexClass]
  exact ⟨fun h' => sameComponent_trans (sameComponent_symm h) h',
    fun h' => sameComponent_trans h h'⟩

omit [DecidableEq V] in
private theorem representative_eq_iff {G : Finset (V × V)} {B : Finset V}
    {u v : ↥B} :
    representative G B u = representative G B v ↔ sameComponent G u v := by
  constructor
  · intro he
    apply sameComponent_trans (representative_mem_class G B u)
    rw [he]
    exact sameComponent_symm (representative_mem_class G B v)
  · intro h
    have hc := indexClass_eq (B := B) h
    apply (Fintype.equivFin ↥B).injective
    unfold representative
    simp only [Equiv.apply_symm_apply]
    apply le_antisymm
    · apply min'_le
      rw [hc]
      exact min'_mem _ _
    · apply min'_le
      rw [← hc]
      exact min'_mem _ _

private noncomputable def signatureOfMap (B : Finset V) (q : ↥B → ↥B) :
    Finset (V × V) :=
  by
    classical
    exact (B ×ˢ B).filter fun e =>
      if h₁ : e.1 ∈ B then
        if h₂ : e.2 ∈ B then q ⟨e.1,h₁⟩ = q ⟨e.2,h₂⟩ else False
      else False

/-- This set contains all boundary signatures. -/
noncomputable def signatures (B : Finset V) : Finset (Finset (V × V)) :=
  by
    classical
    exact univ.image (signatureOfMap B)

theorem signature_mem_signatures (B : Finset V) (G : Finset (V × V)) :
    signature B G ∈ signatures B := by
  classical
  refine mem_image.mpr ⟨representative G B,mem_univ _,?_⟩
  ext e
  constructor
  · intro he
    simp only [signatureOfMap,mem_filter,mem_product] at he
    obtain ⟨⟨h₁,h₂⟩,hr⟩ := he
    simp only [dif_pos h₁,dif_pos h₂] at hr
    exact mem_signature.mpr ⟨h₁,h₂,representative_eq_iff.mp hr⟩
  · intro he
    obtain ⟨h₁,h₂,hc⟩ := mem_signature.mp he
    simp only [signatureOfMap,mem_filter,mem_product]
    refine ⟨⟨h₁,h₂⟩,?_⟩
    simpa only [dif_pos h₁,dif_pos h₂] using
      (representative_eq_iff (G := G) (B := B)
        (u := ⟨e.1,h₁⟩) (v := ⟨e.2,h₂⟩)).mpr hc

/-- The number of boundary signatures is at most `|B| ^ |B|`. -/
theorem signatures_card (B : Finset V) :
    (signatures B).card ≤ B.card ^ B.card := by
  classical
  calc
    (signatures B).card ≤ (univ : Finset (↥B → ↥B)).card := card_image_le
    _ = B.card ^ B.card := by simp [Fintype.card_fun]

#print axioms live_of_connected
#print axioms replace_connected
#print axioms signature_mem_signatures
#print axioms signatures_card

end TourDecomposition
