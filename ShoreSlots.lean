import EvenComponents

/-!
# Endpoint slots on an independent set

No edge has its two endpoints in `B`.
The function `shoreSlot` sends each edge to its endpoint in `B`, or to `none` if the edge has no endpoint in `B`.
For each vertex in `B`, the fiber in `F` is equal to the cut of the vertex in `F`.
-/

namespace RailBridge.Uniform
open Finset

private def shoreSlot {V E : Type} [DecidableEq V]
    (g : E → V × V) (B : Finset V) (e : E) : Option ↥B :=
  if h1 : (g e).1 ∈ B then some ⟨(g e).1, h1⟩
  else if h2 : (g e).2 ∈ B then some ⟨(g e).2, h2⟩
  else none

private lemma shoreSlot_eq_some_iff {V E : Type} [DecidableEq V] [Fintype E]
    (g : E → V × V) (B : Finset V) (hi : ∀ e, (g e).1 ∈ B → (g e).2 ∉ B)
    (e : E) (v : ↥B) :
    shoreSlot g B e = some v ↔ e ∈ border g {v.val} := by
  unfold shoreSlot
  by_cases h1 : (g e).1 ∈ B
  · have h2 : (g e).2 ≠ v.val := fun h => hi e h1 (h ▸ v.2)
    simp [h1, h2, Subtype.ext_iff]
  · have h1v : (g e).1 ≠ v.val := fun h => h1 (h ▸ v.2)
    by_cases h2 : (g e).2 ∈ B
    · simp [h1, h1v, h2, Subtype.ext_iff]
    · have h2v : (g e).2 ≠ v.val := fun h => h2 (h ▸ v.2)
      simp [h1, h1v, h2, h2v]

/-- Give a function `a : E → Option ↥B`. Each fiber in `F` is equal to the cut of the vertex in `F`. -/
theorem shore_slots {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (B : Finset V)
    (hi : ∀ e, (g e).1 ∈ B → (g e).2 ∉ B) :
    ∃ a : E → Option ↥B, ∀ v : ↥B, ∀ F : Finset E,
      (F.filter fun e => a e = some v) = F ∩ border g {v.val} := by
  refine ⟨shoreSlot g B, fun v F => ?_⟩
  ext e
  simp [shoreSlot_eq_some_iff g B hi]

end RailBridge.Uniform

#print axioms RailBridge.Uniform.shore_slots
