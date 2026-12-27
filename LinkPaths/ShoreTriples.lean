import LinkPaths.Requests
import LinkPaths.TwoTriples
import LinkPaths.Extension

/-!
# Two triples on a six-edge shore

Each port contributes one unit to the local cut bound. The two
triples can have any positions on the internal edges.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {t : Hub → V} {A B M : Finset E} {p c : E → Fin 3}

/-- A six-edge shore in a graph of minimum cut six contains three
edge-disjoint connected spanning sets. -/
theorem shore_classes
    (hw : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      6 ≤ (border g S).card + (univ.filter fun w => t w ∈ S).card) :
    ∃ p : E → Fin 3, ∀ i, Connected g (univ.filter fun e => p e = i) := by
  let q (v : V) := (univ.filter fun w => t w = v).card
  have hh (S : Finset V) : (∑ v ∈ S, q v) = (univ.filter fun w => t w ∈ S).card :=
    sum_card_fiberwise_eq_card_filter univ S t
  have h : (∑ v, q v) ≤ 2 * Fintype.card (Fin 3) := by
    rw [hh]
    simp [Hub]
  obtain ⟨p,_,hp⟩ := Precolor.extend (M := ∅) (c := fun _ => (0 : Fin 3)) (g := g) q h
    (fun S hs hn => by simpa [Precolor.width,Precolor.seen,hh S] using hw S hs hn)
  exact ⟨p,hp⟩

/-- Two arbitrary disjoint triples can have fixed distinct labels in
the interior. The labels precede all even requests on the six ports. -/
theorem shore_triples
    (hw : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      6 ≤ (border g S).card + (univ.filter fun w => t w ∈ S).card)
    (hr : ∀ v, incidences g t (fun _ => true) (fun _ => true) true v = 6)
    (ha : A.card ≤ 3) (hb : B.card ≤ 3) (hd : Disjoint A B) :
    ∃ c : E → Fin 3, Set.InjOn c A ∧ Set.InjOn c B ∧ Response g t (A ∪ B) c := by
  obtain ⟨p,hp⟩ := shore_classes hw
  obtain ⟨c,h₁,h₂,hc⟩ := Precolor.short_groups (t (false,0)) hp ha hb hd
  exact ⟨c,h₁,h₂,response_of_omissions hr hc⟩

#print axioms shore_triples

end
end RailBridge.SixBlock
