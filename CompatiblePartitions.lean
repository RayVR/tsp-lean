import DominoPrice
import Mathlib.Order.Partition.Finpartition

/-!
# Compatible partitions

Two partitions are compatible if one part of each suffices to
cover the vertices. Thus a triple can have three different labels
in at most one of two compatible partitions.
-/

namespace HalfCuts
open Finset Domino
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The part that contains v, as an element of the finite label set. -/
def label (P : Finpartition (univ : Finset V)) (v : V) : ↥P.parts :=
  ⟨P.part v,P.part_mem.mpr (mem_univ _)⟩

theorem label_surjective (P : Finpartition (univ : Finset V)) :
    Function.Surjective (label P) := by
  rintro ⟨A,hA⟩
  obtain ⟨v,hv⟩ := P.nonempty_of_mem_parts hA
  exact ⟨v,Subtype.ext (P.part_eq_of_mem hA hv)⟩

def Compatible (P Q : Finpartition (univ : Finset V)) : Prop :=
  ∃ a b, ∀ v, label P v = a ∨ label Q v = b

theorem Compatible.symm {P Q : Finpartition (univ : Finset V)} (h : Compatible P Q) :
    Compatible Q P := by
  obtain ⟨a,b,ha⟩ := h
  exact ⟨b,a,fun v => (ha v).symm⟩

theorem Compatible.no_common {P Q : Finpartition (univ : Finset V)} (h : Compatible P Q)
    (u v w : V)
    (hp : label P u ≠ label P v ∧ label P u ≠ label P w ∧ label P v ≠ label P w) :
    ¬ (label Q u ≠ label Q v ∧ label Q u ≠ label Q w ∧ label Q v ≠ label Q w) := by
  obtain ⟨a,b,ha⟩ := h
  intro hq
  have hu := ha u
  have hv := ha v
  have hw := ha w
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rcases hw with hw|hw
  all_goals first
    | exact hp.1 (hu.trans hv.symm)
    | exact hp.2.1 (hu.trans hw.symm)
    | exact hp.2.2 (hv.trans hw.symm)
    | exact hq.1 (hu.trans hv.symm)
    | exact hq.2.1 (hu.trans hw.symm)
    | exact hq.2.2 (hv.trans hw.symm)

/-- Count the cells of all the partitions, with their multiplicities. -/
def cells (s : Finset (Finpartition (univ : Finset V))) : ℕ := ∑ P ∈ s, P.parts.card

/-- The sum of the unit distances between labels. -/
def changes (s : Finset (Finpartition (univ : Finset V))) (a b : V) : ℕ :=
  ∑ P ∈ s, step (label P) a b

/-- Add the smallest possible charge for the specified handle parity. -/
def rounded (d : V → V → ℕ) (H : V → ℕ) (a b : V) : ℝ :=
  ((d a b + (d a b + H a + H b) % 2 : ℕ) : ℝ)

omit [Fintype V] [DecidableEq V] in
theorem rounded_mono {d e : V → V → ℕ} (H : V → ℕ)
    (a b : V) (h : d a b ≤ e a b) :
    rounded d H a b ≤ rounded e H a b := by
  unfold rounded
  norm_cast
  omega

end
end HalfCuts
