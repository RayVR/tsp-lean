import BoundaryRank
import ArcTables
import ArcReach

namespace TourDecomposition

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Use only the signature entries for boundary vertices. -/
def boundaryGraph (B : Finset V) (G : Finset (V × V)) : Finset (↥B × ↥B) :=
  univ.filter fun e => (e.1.1, e.2.1) ∈ signatureTest B G

theorem mem_boundaryGraph {B : Finset V} {G : Finset (V × V)} {u v : ↥B} :
    (u, v) ∈ boundaryGraph B G ↔ (u.1, v.1) ∈ signatureTest B G := by
  simp [boundaryGraph]

private def boundaryExtension (B : Finset V) (G : Finset (V × V))
    (f : ↥B → Bool) (v : V) : Bool :=
  decide (∃ b : ↥B, reaches G v b.1 ∧ f b = true)

private theorem boundaryExtension_eq_true {B : Finset V} {G : Finset (V × V)}
    {f : ↥B → Bool} {v : V} :
    boundaryExtension B G f v = true ↔
      ∃ b : ↥B, reaches G v b.1 ∧ f b = true := by
  simp [boundaryExtension]

private theorem reaches_edge_iff {G : Finset (V × V)} {x y v : V}
    (hxy : (x, y) ∈ G) : reaches G x v ↔ reaches G y v := by
  rw [reaches_iff_agrees, reaches_iff_agrees]
  constructor
  · intro h f hf
    exact (hf (x, y) hxy).symm.trans (h f hf)
  · intro h f hf
    exact (hf (x, y) hxy).trans (h f hf)

private theorem boundaryExtension_respects (B : Finset V) (G : Finset (V × V))
    (f : ↥B → Bool) : respects G (boundaryExtension B G f) := by
  intro e he
  apply Bool.eq_iff_iff.mpr
  simp only [boundaryExtension_eq_true]
  constructor
  · rintro ⟨b, hb, hfb⟩
    exact ⟨b, (reaches_edge_iff he).mp hb, hfb⟩
  · rintro ⟨b, hb, hfb⟩
    exact ⟨b, (reaches_edge_iff he).mpr hb, hfb⟩

private theorem boundaryExtension_boundary {B : Finset V} {G : Finset (V × V)}
    {f : ↥B → Bool}
    (hf : ∀ e ∈ boundaryGraph B G, f e.1 = f e.2) (b : ↥B) :
    boundaryExtension B G f b.1 = f b := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨w, hr, hfw⟩ := boundaryExtension_eq_true.mp h
    have hs : (b.1, w.1) ∈ signature B G :=
      mem_signature.mpr ⟨b.2, w.2, reaches_iff_agrees.mp hr⟩
    have ht : (b.1, w.1) ∈ signatureTest B G := by
      rw [signatureTest_eq_signature]
      exact hs
    exact (hf (b, w) (mem_boundaryGraph.mpr ht)).trans hfw
  · intro hfb
    apply boundaryExtension_eq_true.mpr
    refine ⟨b, ?_, hfb⟩
    exact reaches_iff_reachable.mpr ⟨SimpleGraph.Walk.nil⟩

private def zmodBit (x : ZMod 2) : Bool := decide (x = 1)

private theorem zmodBit_injective : Function.Injective zmodBit := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp [zmodBit] at h ⊢

private def boolZmod (x : Bool) : ZMod 2 := if x then 1 else 0

private theorem boolZmod_injective : Function.Injective boolZmod := by
  intro x y h
  cases x <;> cases y <;> simp [boolZmod] at h ⊢

private theorem boundaryGraph_agrees {B : Finset V} {G : Finset (V × V)}
    {e : ↥B × ↥B} (he : e ∈ boundaryGraph B G)
    {f : V → Bool} (hf : respects G f) : f e.1.1 = f e.2.1 := by
  have ht : (e.1.1, e.2.1) ∈ signatureTest B G := mem_boundaryGraph.mp he
  rw [signatureTest_eq_signature] at ht
  exact (mem_signature.mp ht).2.2 f hf

/-- Global connectivity makes the two boundary signatures connected. -/
theorem boundaryGraph_connected_of_connected
    {B C : Finset V} {G H : Finset (V × V)}
    (hc : connected (G ∪ H)) (_hB : B.Nonempty)
    (hG : ∀ e ∈ G, (e.1 ∈ C ∨ e.1 ∈ B) ∧ (e.2 ∈ C ∨ e.2 ∈ B))
    (hH : ∀ e ∈ H, (e.1 ∉ C ∨ e.1 ∈ B) ∧ (e.2 ∉ C ∨ e.2 ∈ B)) :
    BoundaryRank.connected (boundaryGraph B G ∪ boundaryGraph B H) := by
  intro f hf i j
  have hfG : ∀ e ∈ boundaryGraph B G, f e.1 = f e.2 :=
    fun e he => hf e (mem_union_left _ he)
  have hfH : ∀ e ∈ boundaryGraph B H, f e.1 = f e.2 :=
    fun e he => hf e (mem_union_right _ he)
  let q : ↥B → Bool := fun b => zmodBit (f b)
  let gG := boundaryExtension B G q
  let gH := boundaryExtension B H q
  have hqG : ∀ e ∈ boundaryGraph B G, q e.1 = q e.2 := by
    intro e he
    exact congrArg zmodBit (hfG e he)
  have hqH : ∀ e ∈ boundaryGraph B H, q e.1 = q e.2 := by
    intro e he
    exact congrArg zmodBit (hfH e he)
  have hgGB (b : ↥B) : gG b.1 = q b := boundaryExtension_boundary hqG b
  have hgHB (b : ↥B) : gH b.1 = q b := boundaryExtension_boundary hqH b
  let g := fun v => if v ∈ C then gG v else gH v
  have hgG : respects G g := by
    intro e he
    have heq := boundaryExtension_respects B G q e he
    obtain ⟨h₁, h₂⟩ := hG e he
    have hleft : g e.1 = gG e.1 := by
      by_cases hC : e.1 ∈ C
      · simp [g, hC]
      · obtain ⟨b, hb⟩ : ∃ b : ↥B, b.1 = e.1 :=
          ⟨⟨e.1, h₁.resolve_left hC⟩, rfl⟩
        simp only [g, hC, if_false, ← hb, hgGB b, hgHB b, ite_self]
    have hright : g e.2 = gG e.2 := by
      by_cases hC : e.2 ∈ C
      · simp [g, hC]
      · obtain ⟨b, hb⟩ : ∃ b : ↥B, b.1 = e.2 :=
          ⟨⟨e.2, h₂.resolve_left hC⟩, rfl⟩
        simp only [g, hC, if_false, ← hb, hgGB b, hgHB b, ite_self]
    rw [hleft, hright]
    exact heq
  have hgH : respects H g := by
    intro e he
    have heq := boundaryExtension_respects B H q e he
    obtain ⟨h₁, h₂⟩ := hH e he
    have hleft : g e.1 = gH e.1 := by
      by_cases hC : e.1 ∈ C
      · obtain ⟨b, hb⟩ : ∃ b : ↥B, b.1 = e.1 :=
          ⟨⟨e.1, h₁.resolve_left (not_not.mpr hC)⟩, rfl⟩
        simp only [g, hC, if_true, ← hb, hgGB b, hgHB b, ite_self]
      · simp [g, hC]
    have hright : g e.2 = gH e.2 := by
      by_cases hC : e.2 ∈ C
      · obtain ⟨b, hb⟩ : ∃ b : ↥B, b.1 = e.2 :=
          ⟨⟨e.2, h₂.resolve_left (not_not.mpr hC)⟩, rfl⟩
        simp only [g, hC, if_true, ← hb, hgGB b, hgHB b, ite_self]
      · simp [g, hC]
    rw [hleft, hright]
    exact heq
  have hg : respects (G ∪ H) g :=
    fun e he => (mem_union.mp he).elim (hgG e) (hgH e)
  apply zmodBit_injective
  change q i = q j
  have hi : g i.1 = q i := by
    by_cases hC : i.1 ∈ C <;> simp [g, hC, hgGB i, hgHB i]
  have hj : g j.1 = q j := by
    by_cases hC : j.1 ∈ C <;> simp [g, hC, hgGB j, hgHB j]
  exact hi.symm.trans ((hc g hg i.1 j.1).trans hj)

/-- Boundary connectivity and two live sides imply global connectivity. -/
theorem connected_of_boundaryGraph_connected
    {B C : Finset V} {G H : Finset (V × V)}
    (hconn : BoundaryRank.connected (boundaryGraph B G ∪ boundaryGraph B H))
    (hG : live C B G) (hH : live Cᶜ B H) (hB : B.Nonempty) :
    connected (G ∪ H) := by
  intro f hf i j
  have hfG : respects G f := fun e he => hf e (mem_union_left _ he)
  have hfH : respects H f := fun e he => hf e (mem_union_right _ he)
  let q : ↥B → ZMod 2 := fun b => boolZmod (f b.1)
  have hq : BoundaryRank.respects (boundaryGraph B G ∪ boundaryGraph B H) q := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact congrArg boolZmod (boundaryGraph_agrees he hfG)
    · exact congrArg boolZmod (boundaryGraph_agrees he hfH)
  obtain ⟨w, hw⟩ := hB
  let wb : ↥B := ⟨w, hw⟩
  have hboundary : ∀ u ∈ B, f u = f w := by
    intro u hu
    apply boolZmod_injective
    exact hconn q hq ⟨u, hu⟩ wb
  have hall : ∀ v, f v = f w := by
    intro v
    by_cases hv : v ∈ C
    · exact hG f hfG (f w) hboundary v hv
    · apply hH f hfH (f w) hboundary v
      simp [hv]
  exact (hall i).trans (hall j).symm

#print axioms boundaryGraph_connected_of_connected
#print axioms connected_of_boundaryGraph_connected

end TourDecomposition
