import TwoLive

/-!
# Deletion of a vertex with the two colors

Each split at the selected vertex has probability one third.
Each color has degree two there. Thus paths of that color survive deletion.
-/

namespace RailBridge.Paired
open Finset PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {e : Fin 4 → E} {A B C : V → E}

theorem TwoLive.split (h : TwoLive g) (hg : Quartic g) (he : Ports g e)
    (hm : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (hC : ∀ v, C v ∈ star g (some v)) :
    EdgeLaw g A B C e (omitState 0) := by
  obtain ⟨b,hb⟩ := he.ends
  obtain ⟨_|a,ha,_,I,_,p,x,hp,ht,hx,hconn,hs,hl,hd,hu,_⟩ :=
    h none (some (b 0)) (by simp) (he.shared (hb 0)) _ _ (he.extend_marks hm 0)
  · exact (ha rfl).elim
  have hn (i) := he.live (hx i) (hs i)
  have hb' : ∀ v, 2/3 ≤ sep p x (A v) (B v) := fun v => (hd (some v)).ge
  refine ⟨a,I,inferInstance,p,x,hp,ht,hx,ColorRank.edge hg a ?_,hb',
    fun v => hu (some v) _ (hm v).1 _ (hC v),live_masses he ht hx hn (hu none)⟩
  apply rank_of_two_vertices a a A B hp ht hb'
  · intro i v c hc f hf
    obtain ⟨w,hw⟩ := PairRank.Flat.extend (even_color (hx i) hg c)
      (he.two_of_split (hx i) (hn i) c) (show Flat (interior g a) _ f from hf)
    refine .inl (hconn i c _ hw (some v) (some a) ?_ (hl i c))
    rcases hc with hv|hv
    · exact ⟨A v,(hm v).1,hv.symm⟩
    · exact ⟨B v,(hm v).2.1,hv.symm⟩
  · simp

#print axioms TwoLive.split

end
end RailBridge.Paired
