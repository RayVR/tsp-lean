import XorCharacters
import OrderedSplit
import StepScope
import StepNext
import TripleOrder

/-!
# Degree of a path through a Boolean order

The key and all successors at one vertex use at most five input bits.
A directed path test also uses the keys of the two endpoints.
-/

namespace XorTour
open XorCharacters OrderedCycle XorExpansion Finset
noncomputable section

section
variable {V W : Type} [DecidableEq V]

/-- The key of a vertex and its outgoing arc depend on the same five bits. -/
def LocalKeys (f : (V → Bool) → W → ℕ) : Prop :=
  ∀ u, ∃ S : Finset V, S.card ≤ 5 ∧
    ∀ ω τ, (∀ i ∈ S, ω i = τ i) → f ω u = f τ u ∧
      ∀ v, x f u v ω = x f u v τ

theorem LocalKeys.arc {f : (V → Bool) → W → ℕ} (h : LocalKeys f) (u v : W) :
    x f u v ∈ degreeSpace 5 := by
  obtain ⟨S,hS,h⟩ := h u
  exact degreeSpace_mono hS (degree_of_dependsOn (Q := S) (f := x f u v)
    fun ω τ he => (h ω τ he).2 v)

theorem LocalKeys.path {f : (V → Bool) → W → ℕ} (h : LocalKeys f) (a b u v : W) :
    p f a b u v ∈ degreeSpace 15 := by
  obtain ⟨A,hA,ha⟩ := h a
  obtain ⟨B,hB,hb⟩ := h b
  obtain ⟨U,hU,hu⟩ := h u
  have hsize : (A ∪ B ∪ U).card ≤ 15 := by
    have := card_union_le A B
    have := card_union_le (A ∪ B) U
    omega
  apply degreeSpace_mono hsize
  apply degree_of_dependsOn
  intro ω τ he
  have ea := (ha ω τ fun i hi => he i (mem_union_left _ (mem_union_left _ hi))).1
  have eb := (hb ω τ fun i hi => he i (mem_union_left _ (mem_union_right _ hi))).1
  have eu := hu ω τ fun i hi => he i (mem_union_right _ hi)
  unfold p
  rw [ea,eb,eu.1,eu.2 v]

end

variable {n : ℕ} (P : Ports n) (b : Eqn n → Bool)

theorem node_size [NeZero n] : 3 ≤ Fintype.card (Node n) := by
  rw [node_card]
  have := NeZero.pos n
  omega

theorem local_key : LocalKeys (key P b) := by
  intro u
  obtain ⟨S,hS,h⟩ := step_scope P b u
  refine ⟨S,hS,fun ω τ he => ⟨(h ω τ he).1,?_⟩⟩
  intro v
  simp only [x,next_iff,(h ω τ he).2]

theorem local_triple [NeZero n] :
    LocalKeys (fun ω => tripleKey (key P b ω)) := by
  intro u
  obtain ⟨S,hS,h⟩ := step_scope P b u.1
  refine ⟨S,hS,fun ω τ he => ⟨?_,?_⟩⟩
  · simp only [tripleKey,(h ω τ he).1]
  · intro v
    have hn : 2 ≤ Fintype.card (Node n) := (by decide : 2 ≤ 3).trans node_size
    simp only [x,triple_next_iff hn _ (key_inj P b _),next_iff,(h ω τ he).2]

#print axioms LocalKeys.arc
#print axioms LocalKeys.path
#print axioms local_key
#print axioms local_triple
end
end XorTour
