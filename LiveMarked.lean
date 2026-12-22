import TwoLive

/-!
# The full rank test before root deletion

Use one edge to select the two specified vertices. All active vertices
of a color have a path to the first vertex in that color.
-/
namespace RailBridge.Paired
open Finset

variable {V E : Type} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V}

/-- A law with connected colors gives a marked law for each choice of marks. -/
theorem TwoLive.marked (h : TwoLive g) : Marked g := by
  intro A B hm
  let v := Classical.choice (inferInstance : Nonempty V)
  let e := A v
  have hne : (g e).1 ≠ (g e).2 := nonloop_of_mem_star (hm v).1
  have hadj : (star g (g e).1 ∩ star g (g e).2).Nonempty :=
    ⟨e,by simp [star,hne,Ne.symm hne]⟩
  obtain ⟨a,_,_,Ω,inst,p,x,hp,ht,he,hc,hs,_,hd,hu,_⟩ := h _ _ hne hadj A B hm
  refine ⟨Ω,inst,p,x,hp,ht,he,?_,hd,hu⟩
  apply rank_of_two_vertices (g e).1 (g e).1 A B hp ht (fun w => (hd w).ge)
  · intro i w c hw f hf
    apply Or.inl
    apply hc i c f hf w _ _ (hs i c)
    rcases hw with hw|hw
    · exact ⟨_,(hm w).1,hw.symm⟩
    · exact ⟨_,(hm w).2.1,hw.symm⟩
  · simp

#print axioms TwoLive.marked
end RailBridge.Paired
