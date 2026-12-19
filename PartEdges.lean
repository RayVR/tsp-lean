import TightEdges
import PartsOfShore

/-!
# Edges of a partition

An internal edge stays in one part or connects two different parts.
The full edge set is the disjoint union of these two types.
-/
namespace CutParityLaw

open Finset RailBridge

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V} {S : Finset V}
    {P : Finpartition S}

def between (g : E → V × V) (P : Finpartition S) : Finset E :=
  (body g S).filter fun e => P.part (g e).1 ≠ P.part (g e).2

@[simp] theorem mem_between (e : E) :
    e ∈ between g P ↔ ((g e).1 ∈ S ∧ (g e).2 ∈ S) ∧ P.part (g e).1 ≠ P.part (g e).2 := by
  simp [between]

theorem part_body (P : Finpartition S) (i : P.parts) (x : ↥(body g i)) :
    x.val ∈ body g S ∧ P.part (g x).1 = i.val ∧ P.part (g x).2 = i.val := by
  obtain ⟨h₁,h₂⟩ := (mem_body _).mp x.property
  exact ⟨(mem_body _).mpr ⟨part_sub P i h₁,part_sub P i h₂⟩,
    P.part_eq_of_mem i.property h₁,P.part_eq_of_mem i.property h₂⟩

def assembly (g : E → V × V) (P : Finpartition S) :
    ((Σ i : P.parts, ↥(body g i)) ⊕ ↥(between g P)) → ↥(body g S)
  | .inl ⟨i,x⟩ => ⟨x,(part_body P i x).1⟩
  | .inr b => ⟨b,(mem_filter.mp b.property).1⟩

theorem assembled (g : E → V × V) (P : Finpartition S) :
    Function.Bijective (assembly g P) := by
  have hd (i : P.parts) (x : ↥(body g i)) : x.val ∉ between g P := by
    obtain ⟨_,h₁,h₂⟩ := part_body P i x
    exact fun h => ((mem_between _).mp h).2 (h₁.trans h₂.symm)
  constructor
  · rintro (⟨i,x⟩|b) (⟨j,y⟩|d) he
    · have hx : x.val = y.val := congrArg Subtype.val he
      have hi : i = j := Subtype.ext (((part_body P i x).2.1).symm.trans
        ((congrArg (fun e => P.part (g e).1) hx).trans (part_body P j y).2.1))
      subst j
      rw [show x = y from Subtype.ext hx]
    · have hx : x.val = d.val := congrArg Subtype.val he
      exact (hd i x (hx.symm ▸ d.property)).elim
    · have hx : y.val = b.val := congrArg Subtype.val he.symm
      exact (hd j y (hx.symm ▸ b.property)).elim
    · have hx := congrArg Subtype.val he
      exact congrArg Sum.inr (Subtype.ext hx)
  · intro x
    obtain ⟨h₁,h₂⟩ := (mem_body _).mp x.property
    by_cases he : P.part (g x).1 = P.part (g x).2
    · let i := cell P (core g S x).1
      have hx : x.val ∈ body g i := (mem_body _).mpr
        ⟨P.mem_part h₁,show (g x).2 ∈ P.part (g x).1 by rw [he]; exact P.mem_part h₂⟩
      exact ⟨.inl ⟨i,⟨x,hx⟩⟩,rfl⟩
    exact ⟨.inr ⟨x,mem_filter.mpr ⟨x.property,he⟩⟩,rfl⟩

def mergeVertices (P : Finpartition S) (v : Σ i : P.parts, ↥i.val) : S :=
  ⟨v.2,part_sub P v.1 v.2.property⟩

theorem merge_onto (P : Finpartition S) : Function.Surjective (mergeVertices P) :=
  fun v => ⟨⟨cell P v,⟨v,cell_mem P v⟩⟩,rfl⟩

def blockEdge (g : E → V × V) (P : Finpartition S) (b : ↥(between g P)) :
    P.parts × P.parts :=
  let x := core g S (assembly g P (.inr b))
  (cell P x.1,cell P x.2)

theorem block_loopless (b : ↥(between g P)) :
    (blockEdge g P b).1 ≠ (blockEdge g P b).2 :=
  fun he => ((mem_between _).mp b.property).2 (congrArg Subtype.val he)

#print axioms assembled
#print axioms merge_onto
#print axioms block_loopless

end
end CutParityLaw
