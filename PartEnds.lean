import PartCutSize

/-!
# The boundary of each part

A child boundary edge goes to the root or a different child.
The edge and the part specify its port.
-/
namespace CutParityLaw

open Finset RailBridge

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V} {S : Finset V}
    {P : Finpartition S}

theorem nested_rim {T : Finset V} (ht : T ⊆ S) (x : ↥(rim g S)) :
    x.val ∈ rim g T ↔ (near g S x).val ∈ T := by
  have h := (mem_rim _).mp x.property
  rw [mem_rim]
  by_cases h₁ : (g x).1 ∈ S
  · have h₂ : (g x).2 ∉ T := fun hy => h (iff_of_true h₁ (ht hy))
    rw [near_left x h₁]
    simp [h₂]
  · have h₂ : (g x).2 ∈ S := by tauto
    rw [near_right x h₂]
    simp [mt (@ht (g x).1) h₁]

theorem rim_part (P : Finpartition S) (x : ↥(rim g S)) (i : P.parts) :
    x.val ∈ rim g i ↔ cell P (near g S x) = i :=
  (nested_rim (part_sub P i) x).trans (cell_eq P).symm

theorem between_part (b : ↥(between g P)) (i : P.parts) :
    b.val ∈ rim g i ↔ (blockEdge g P b).1 = i ∨ (blockEdge g P b).2 = i := by
  let x := core g S (assembly g P (.inr b))
  have hn : cell P x.1 ≠ cell P x.2 := block_loopless b
  rw [mem_rim]
  change ¬ (x.1.val ∈ i.val ↔ x.2.val ∈ i.val) ↔ cell P x.1 = i ∨ cell P x.2 = i
  rw [← cell_eq P,← cell_eq P]
  have h : ¬ (cell P x.1 = i ∧ cell P x.2 = i) := fun h => hn (h.1.trans h.2.symm)
  tauto

theorem part_external (i : P.parts) (x : ↥(rim g i)) :
    x.val ∈ rim g S ∨ x.val ∈ between g P := by
  have h := (mem_rim _).mp x.property
  by_cases h' : x.val ∈ rim g S
  · exact Or.inl h'
  have hs := not_not.mp (mt (mem_rim _).mpr h')
  have h₁ : (g x).1 ∈ S := by
    by_contra hn
    exact h (iff_of_false (mt (@part_sub _ _ _ P i (g x).1) hn)
      (mt (@part_sub _ _ _ P i (g x).2) (mt hs.mpr hn)))
  refine Or.inr ((mem_between _).mpr ⟨⟨h₁,hs.mp h₁⟩,?_⟩)
  intro he
  apply h
  exact (cell_eq P (v := ⟨_,h₁⟩) (i := i)).symm.trans
    ((show cell P ⟨_,h₁⟩ = i ↔ cell P ⟨_,hs.mp h₁⟩ = i by
      rw [show cell P ⟨_,h₁⟩ = cell P ⟨_,hs.mp h₁⟩ from Subtype.ext he]).trans (cell_eq P))

variable (r : Fin 4 ≃ ↥(rim g S)) (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i))

def socket (i : P.parts) (e : E) (h : e ∈ rim g i) : P.parts × Fin 4 :=
  (i,(d i).symm ⟨e,h⟩)

def parentEnd (j : Fin 4) : P.parts × Fin 4 :=
  socket d (cell P (near g S (r j))) (r j) ((rim_part P _ _).mpr rfl)

def partLink (b : ↥(between g P)) : (P.parts × Fin 4) × (P.parts × Fin 4) :=
  (socket d (blockEdge g P b).1 b ((between_part b _).mpr (.inl rfl)),
    socket d (blockEdge g P b).2 b ((between_part b _).mpr (.inr rfl)))

def original (q : P.parts × Fin 4) : E := (d q.1 q.2).val

theorem original_socket (i : P.parts) (e : E) (h : e ∈ rim g i) :
    original d (socket d i e h) = e := by simp [socket,original]

theorem original_inj (p q : P.parts × Fin 4)
    (h : p.1 = q.1) (he : original d p = original d q) : p = q := by
  obtain ⟨i,j⟩ := p
  obtain ⟨l,m⟩ := q
  change i = l at h
  subst l
  exact Prod.ext rfl ((d i).injective (Subtype.ext he))

#print axioms rim_part
#print axioms between_part
#print axioms part_external

end
end CutParityLaw
