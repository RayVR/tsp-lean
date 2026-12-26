import PathLaws

/-!
# Transport paths through equal edge incidences

The same permutation of the four root pins carries all the
decompositions. The child pin orders can change independently.
-/

namespace CutParityLaw.PathPair

open Finset RailBridge Bundle
noncomputable section

variable {I B D : Type} [Fintype B] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

omit [Fintype B] [DecidableEq B] in
theorem sort_pairs (p q : Pattern) (hp : p.1 < 3) (hq : q.1 < 3) (hne : p.1 ≠ q.1) :
    ∃ σ : Equiv.Perm (Fin 4), (∀ j, parity p (σ j) = parity (0,p.2) j) ∧
      ∀ j, parity q (σ j) = parity (1,q.2) j := by
  let a := Equiv.swap (3 : Fin 4) (3 - p.1)
  let b := Equiv.swap (2 : Fin 4) (a (3 - q.1))
  refine ⟨b.trans a,?_⟩
  unfold b a
  decide +revert

def permute (A : PathPair u e) (σ : Equiv.Perm (Fin 4)) (p : Pattern)
    (hp : p.1 < 3) (h : ∀ j, parity A.root (σ j) = parity p j) :
    PathPair (u ∘ σ) e where
  root := p
  child := A.child
  edges := A.edges
  pair := hp
  pairs := A.pairs
  pins j := (A.pins (σ j)).trans (h j)
  ends := A.ends
  connected := A.connected
  other := A.other

variable [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    {v : Fin 4 → I × Fin 4} {d : D → (I × Fin 4) × (I × Fin 4)}

/-- Transport a single decomposition, with no condition on the new child pins. -/
theorem transfer (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (hv : Function.Bijective (pinList v d)) (hn : 2 ≤ Fintype.card I)
    (β : B ≃ D) (hpin : ∀ j, (v j).1 = (u j).1)
    (hβ : ∀ b, lower d (β b) = lower e b ∨ lower d (β b) = (lower e b).swap) :
    ∃ C : PathPair v d, C.root = A.root := by
  let T := A.edges.map β.toEmbedding
  have ht (b) : β b ∈ T ↔ b ∈ A.edges := by simp [T]
  have hc (S : Finset B) (F : Finset D) (hs : Connected (lower e) S)
      (hf : ∀ b, β b ∈ F ↔ b ∈ S) : Connected (lower d) F := by
    intro f h
    apply hs f
    intro b hb
    have hi := h (β b) ((hf b).mpr hb)
    rcases hβ b with hb' | hb' <;> rw [hb'] at hi
    · exact hi
    exact hi.symm
  have ha := hc _ T A.connected ht
  have hb := hc _ Tᶜ A.other (by intro b; simp [ht])
  obtain ⟨c,hc',he⟩ := assign hv (parity A.root) T
  have hh (i : I) : hit (lower d) T i = hit (lower e) A.edges i := by
    unfold hit Paired.star
    rw [sum_filter,sum_filter,← Equiv.sum_comp β]
    apply sum_congr rfl
    intro b _
    rcases hβ b with h | h <;> simp [h,ht,iff_comm]
  have hz (i) : outside v (parity A.root) i + hit (lower d) T i = 0 := by
    simpa [hh,outside,hpin] using A.even_sum hu i
  obtain ⟨C,hC,_⟩ := of_bits hv hn A.root A.pair ha hb c hc' he hz
  exact ⟨C,hC⟩

#print axioms sort_pairs
#print axioms transfer

end
end CutParityLaw.PathPair
