import CycleMixtures.Transfer
import TripleLines.Expanders
import TenCutColors

/-!
# Repeated path substitutions with the same cost bound

A passage transfers the two rows and all their vertex weights.
The uniform distribution on the new graph supplies the other part of the proof.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V W E F I : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] [Fintype I] [DecidableEq I]
    [Nonempty V] {g : E ⊕ I → V × V} {h : F → W × W} {z : I → W × W}
    {p : E ⊕ I → Bool} {a b : ℝ}

/-- An arbitrary passage preserves the certificate if minimum cut four holds after insertion. -/
theorem Witness.passage (ht : Witness g p a b) {t : Fin 3 → F → Bool}
    (hp : Passage h z (ports (fun _ => p)) t) (hl : ∀ e, (h e).1 ≠ (h e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (extend g h z) f) :
    Witness (extend g h z) (extendRows (fun _ => p) t 0) a b := by
  have hnl := extend_loopless ht.loopless hl z
  have hq : Quartic (extend g h z) := by
    refine ⟨fun v => ?_,hc⟩
    have hd := hp.regular (ht.quartic.regular ht.loopless) (fun u => if u = v then 1 else 0)
    rw [Ten.star_degree hnl univ (fun u => if u = v then 1 else 0)] at hd
    simpa [mul_ite] using hd
  refine ⟨hq,hnl,?_,ht.prob,ht.small,?_⟩
  · intro d f
    rw [expand_sum]
    exact (congrArg₂ (· + ·) (ht.even d (f ∘ Sum.inl))
      (hp.parity 0 d (f ∘ Sum.inr))).trans (zero_add _)
  obtain ⟨u,w,hu,hw,hf⟩ := ht.weights
  refine ⟨fun d => Sum.elim (u d) (fun _ => 0), Sum.elim w (fun _ => 0),?_,?_,
    hf.transfer (CycleMidpoint.quartic_even ht.quartic) hq ht.prob.1 ht.prob.2 ht.small
      (hp.changes g)⟩
  · intro d
    exact (hu d).transfer (fun f h => hp.labels (i := (0,d)) f h)
  · rintro (v|v)
    · exact hw v
    · simp

open Branch

variable {G : E ⊕ Fin 3 → V × V} {x : E ⊕ Fin 3 → Bool}

/-- Replace any three edges with both colors by one complete bipartite block.
The new links keep their initial colors. -/
theorem Witness.insert_three (ht : Witness G x a b)
    (hm : PathSubtour.Nonconstant (fun i => x (.inr i))) :
    ∃ y, Witness (extend G corners across) y a b ∧
      (∀ e, y (.inl e) = x (.inl e)) ∧
      ∀ i j, y (.inr (.inl (i,j))) = x (.inr i) := by
  obtain ⟨t,hp⟩ := path_passage (s := ports (fun _ => x)) (fun _ => hm)
  exact ⟨_,ht.passage hp (fun e => by simp [corners]) (insert_four ht.quartic.cuts),
    fun _ => rfl,fun _ _ => rfl⟩

#print axioms Witness.passage
#print axioms Witness.insert_three

end
end RailBridge.CycleMixture
