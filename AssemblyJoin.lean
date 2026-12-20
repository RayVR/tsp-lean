import PortAssembly

/-!
# Connection of the assembled graph

An `OpenPair` on the core graph and a `Response` on each piece connect
the two colors of the assembled graph.
-/

namespace RailBridge.TwoPort
open Finset
variable {I : Type} {V E : I → Type}
  {R : Equiv.Perm (Option I × Bool)} {g : ∀ i, E i → V i × V i}
  {a : ∀ i, Bool → V i}

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
variable {D : Finset (Option I)} {S H : Finset (Option I × Bool)} {T J : ∀ i, Finset (E i)}

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] in
private lemma color_connected {P : Finset (Option I × Bool)} {Q : ∀ i, Finset (E i)}
    {X : Finset (Arcs E)}
    (hp : Joins R none P)
    (hq : ∀ i, Connected (g i) (Q i))
    (hP : ∀ p ∈ P, Sum.inl p ∈ X)
    (hQ : ∀ i, ∀ e ∈ Q i, Sum.inr ⟨i, e⟩ ∈ X) :
    Connected (assembly R g a) X := by
  intro f hf
  have hchild (i : I) : ∀ u v : V i, f (.inr ⟨i, u⟩) = f (.inr ⟨i, v⟩) :=
    hq i (fun u => f (.inr ⟨i, u⟩)) fun e he => hf (.inr ⟨i, e⟩) (hQ i e he)
  let z : Option I × Bool → Bool := fun p => f (terminal a p)
  have hz : ∀ p q, z p = z q := by
    refine hp z ?_ ?_
    · rintro (_ | i) hi
      · exact (hi rfl).elim
      · exact hchild i (a i false) (a i true)
    · intro p hpP
      exact hf (.inl p) (hP p hpP)
  have hroot : ∀ u : Sites V, f u = z (none, false) := by
    rintro (b | ⟨i, u⟩)
    · exact hz (none, b) (none, false)
    · exact (hchild i u (a i false)).trans (hz (some i, false) (none, false))
  intro u v
  exact (hroot u).trans (hroot v).symm

theorem assembly_connected (ho : OpenPair R none D S H)
    (ht : ∀ i, Response (g i) (a i) (decide (some i ∈ D)) (T i) (J i)) :
    Connected (assembly R g a) (combined S T ∪ combined H J) ∧
    Connected (assembly R g a) ((combined S T)ᶜ ∪ combined H J) := by
  refine ⟨?_, ?_⟩
  · refine color_connected ho.red (fun i => (ht i).red) ?_ ?_
    · intro p hp
      rcases mem_union.mp hp with hp | hp <;> simp [combined, hp]
    · intro i e he
      rcases mem_union.mp he with he | he <;> simp [combined, he]
  · refine color_connected ho.blue (fun i => (ht i).blue) ?_ ?_
    · intro p hp
      rcases mem_union.mp hp with hp | hp <;> simp_all [combined]
    · intro i e he
      rcases mem_union.mp he with he | he <;> simp_all [combined]

#print axioms assembly_connected

end RailBridge.TwoPort
