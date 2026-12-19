import ChordCover
import RelabelPoint

/-!
# Change of city labels for walk covers

A bijection preserves the cut counts and all unit edges.
-/

namespace ChordLift

open Finset RailBridge.Subdivision

variable {V W : Type} [Fintype V] [Fintype W] {x : V → V → ℝ}

theorem Cover.relabel {k : ℕ} {f : Fin (3*k) → V → V → ℕ}
    (hf : Cover x k f) (e : W ≃ V) :
    Cover (fun u v => x (e u) (e v)) k (fun j u v => f j (e u) (e v)) := by
  refine ⟨fun j u v => hf.symm j _ _,?_,fun u v => hf.bound _ _,fun j u v => hf.unit j _ _⟩
  intro j g hg
  have hn : PathSubtour.Nonconstant (g ∘ e.symm) := by
    obtain ⟨u,v,huv⟩ := hg
    exact ⟨e u,e v,by simpa using huv⟩
  have he : railCut (fun u v => f j (e u) (e v)) g = railCut (f j) (g ∘ e.symm) := by
    simp only [railCut,sum_filter]
    rw [← Equiv.sum_comp e (fun u => if (g ∘ e.symm) u = true then
      ∑ v, if (g ∘ e.symm) v = false then f j u v else 0 else 0)]
    refine sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp e (fun v => if (g ∘ e.symm) v = false then f j (e u) v else 0)]
    simp
  rw [he]
  exact hf.cut j _ hn

#print axioms Cover.relabel

end ChordLift
