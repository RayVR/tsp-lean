import IncidenceCuts
import IncidenceFlow
import OverlapCuts
import RainbowLabels

/-!
# Local triples with a connected overlap

Select a two-factor and its complement in a bipartite atom.
The incidence graph has a connected even set through one specified vertex
and off a second vertex. This set gives the overlap with a second flow.
-/

namespace RailBridge.Binary
open Finset Paired
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : E → ZMod 2} {s t : V}

/-- The result holds for each first two-factor. The two vertices need not be adjacent. -/
theorem spanning_overlap (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V) (hb : ∃ b : V → Bool, ∀ e, b (g e).1 ≠ b (g e).2)
    (hdeg : ∀ v c, ((star g v).filter fun e => x e = c).card = 2)
    (hst : s ≠ t) :
    ∃ (z : V → ZMod 2) (y : E → ZMod 2),
      RealizesMarks g x y z ∧ z s = 1 ∧ z t = 0 ∧
      Connected (incidence g x) (univ.filter fun v => z v = 1) := by
  classical
  haveI : Fintype (CycleNode g x) := Fintype.ofFinite _
  have hcut := incidence_four (x := x) hg (incidence g x) incidence_cover
    incidence_parts fun _ _ hu hw =>
    hu.disagreement_four hg h6 hn hb hdeg hw
  obtain ⟨z,hz,hs,ht,hc⟩ := incidence_flow hcut hst
  obtain ⟨y,hy⟩ := (incidence_flow_iff.mp hz).realize
  exact ⟨z,y,hy,hs,ht,hc⟩

/-- The local conditions and a connected overlap hold for all marks. -/
theorem bipartite_local (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V) (b : V → Bool) (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (hst : s ≠ t) (A B : V → E)
    (hm : ∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) :
    ∃ (x y : E → ZMod 2) (z : V → ZMod 2),
      Flow g x ∧ (∀ v, x (A v) ≠ x (B v)) ∧ (∀ v c, ((star g v).filter fun e => x e = c).card = 2) ∧
      RealizesMarks g x y z ∧ z s = 1 ∧ z t = 0 ∧
      Connected (incidence g x) (univ.filter fun v => z v = 1) ∧
      LocalTriple g s t A B (fun i e => decide (triple x y i e = 1)) := by
  obtain ⟨x,hx,hsep,hdeg⟩ := bipartite_marks hg b hb A B hm
  obtain ⟨z,y,hr,hs,ht,hc⟩ := spanning_overlap hg h6 hn ⟨b,hb⟩ hdeg hst
  exact ⟨x,y,z,hx,hsep,hdeg,hr,hs,ht,hc,(hr.local_rows hg hx (fun v => Or.inl (hsep v)) hs ht).1⟩

/-- A test with no edge marks suffices. The two-factor rule supplies the first flow. -/
theorem independent_of_factors (hg : Quartic g) (b : V → Bool)
    (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (h : ∀ x : E → ZMod 2, Flow g x →
      (∀ v c, ((star g v).filter fun e => x e = c).card = 2) →
      ∀ s t, s ≠ t → (star g s ∩ star g t).Nonempty →
        ∃ (z : V → ZMod 2) (y : E → ZMod 2),
          RealizesMarks g x y z ∧ z s = 1 ∧ z t = 0 ∧
          Connected (incidence g x) (univ.filter fun v => z v = 1) ∧
          RainbowTest g (fun i e => decide (triple x y i e = 1)) z) :
    IndependentMarks g := by
  intro s t hst hadj A B hm
  obtain ⟨x,hx,hsep,hdeg⟩ := bipartite_marks hg b hb A B hm
  obtain ⟨z,y,hr,hs,ht,hc,hz⟩ := h x hx hdeg s t hst hadj
  have hl (e) : (g e).1 ≠ (g e).2 := fun he => hb e (congrArg b he)
  refine ⟨_, (hr.independent_iff hg hl hx hdeg (A := A) (B := B) ?_ hs ht).mpr ⟨hc,hz⟩⟩
  exact fun v => ⟨(hm v).1, (hm v).2.1, hsep v⟩

#print axioms independent_of_factors
#print axioms spanning_overlap
#print axioms bipartite_local
end
end RailBridge.Binary
