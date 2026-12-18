import CutObjectives
import Mathlib.Tactic

namespace FactorGadget

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def defects (S : Finset (V × Option V)) : Finset (V × V) :=
  univ.filter fun e =>
    (e.1, some e.2) ∈ S ∧ (e.2, some e.1) ∉ S

private def ports (S : Finset (V × Option V)) : Finset (V × V) :=
  univ.filter fun e => (e.1, some e.2) ∈ S

private def mutualPairs (S : Finset (V × Option V)) : Finset (V × V) :=
  univ.filter fun e =>
    (e.1, some e.2) ∈ S ∧ (e.2, some e.1) ∈ S

private def noneVertices (S : Finset (V × Option V)) : Finset V :=
  univ.filter fun a => (a, none) ∈ S

private def equalPairs (S : Finset (V × Option V)) : Finset (V × V) :=
  univ.filter fun e => e.1 = e.2 ∧ (e.1, some e.2) ∈ S

private def lowerPairs (S : Finset (V × Option V)) : Finset (V × V) :=
  (mutualPairs S).filter fun e =>
    (Fintype.equivFin V e.1).val < (Fintype.equivFin V e.2).val

private def upperPairs (S : Finset (V × Option V)) : Finset (V × V) :=
  (mutualPairs S).filter fun e =>
    (Fintype.equivFin V e.2).val < (Fintype.equivFin V e.1).val

private theorem card_set (S : Finset (V × Option V)) :
    S.card = (noneVertices S).card + (ports S).card := by
  unfold noneVertices ports
  rw [card_filter, card_filter]
  calc
    S.card = ∑ x : V × Option V, if x ∈ S then 1 else 0 := by
      rw [← card_filter]
      simp
    _ = ∑ a : V, ((if (a, none) ∈ S then 1 else 0) +
          ∑ b : V, if (a, some b) ∈ S then 1 else 0) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_option]
    _ = (∑ a : V, if (a, none) ∈ S then 1 else 0) +
          ∑ e : V × V, if (e.1, some e.2) ∈ S then 1 else 0 := by
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type]

private theorem card_ports (S : Finset (V × Option V)) :
    (ports S).card = (defects S).card + (mutualPairs S).card := by
  have hdecomp : ports S = defects S ∪ mutualPairs S := by
    ext e
    simp only [ports, defects, mutualPairs, mem_filter, mem_univ, true_and, mem_union]
    by_cases h : (e.1, some e.2) ∈ S <;>
      by_cases hr : (e.2, some e.1) ∈ S <;> simp [h, hr]
  have hdisjoint : Disjoint (defects S) (mutualPairs S) := by
    rw [Finset.disjoint_left]
    intro e hd hm
    simp [defects] at hd
    simp [mutualPairs] at hm
    exact hd.2 hm.2
  rw [hdecomp, card_union_of_disjoint hdisjoint]

private theorem card_equal (S : Finset (V × Option V))
    (hcopy : ∀ a, ((a, none) ∈ S ↔ (a, some a) ∈ S)) :
    (equalPairs S).card = (noneVertices S).card := by
  symm
  refine card_bij (fun a _ => (a, a)) ?_ ?_ ?_
  · intro a ha
    simp [noneVertices] at ha
    simp [equalPairs, (hcopy a).mp ha]
  · intro a₁ ha₁ a₂ ha₂ h
    exact Prod.mk.inj h |>.1
  · intro e he
    simp [equalPairs] at he
    refine ⟨e.1, ?_, ?_⟩
    · simp only [noneVertices, mem_filter, mem_univ, true_and]
      apply (hcopy e.1).mpr
      simpa [he.1] using he.2
    · apply Prod.ext
      · rfl
      · exact he.1

private theorem card_upper (S : Finset (V × Option V)) :
    (upperPairs S).card = (lowerPairs S).card := by
  symm
  refine card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    have hl := mem_filter.mp he
    apply mem_filter.mpr
    refine ⟨?_, hl.2⟩
    have hm := mem_filter.mp hl.1
    apply mem_filter.mpr
    exact ⟨mem_univ _, ⟨hm.2.2, hm.2.1⟩⟩
  · intro e₁ he₁ e₂ he₂ h
    rcases Prod.mk.inj h with ⟨h₂, h₁⟩
    exact Prod.ext h₁ h₂
  · intro e he
    have hu := mem_filter.mp he
    refine ⟨(e.2, e.1), ?_, rfl⟩
    apply mem_filter.mpr
    refine ⟨?_, hu.2⟩
    have hm := mem_filter.mp hu.1
    apply mem_filter.mpr
    exact ⟨mem_univ _, ⟨hm.2.2, hm.2.1⟩⟩

private theorem card_mutual (S : Finset (V × Option V))
    (hcopy : ∀ a, ((a, none) ∈ S ↔ (a, some a) ∈ S)) :
    (mutualPairs S).card = (noneVertices S).card + 2 * (lowerPairs S).card := by
  have hdecomp : mutualPairs S = (equalPairs S ∪ lowerPairs S) ∪ upperPairs S := by
    ext e
    simp only [mutualPairs, equalPairs, lowerPairs, upperPairs, mem_filter, mem_univ,
      true_and, mem_union]
    by_cases hm : (e.1, some e.2) ∈ S ∧ (e.2, some e.1) ∈ S
    · by_cases heq : e.1 = e.2
      · simp [hm, heq]
      · have hfin : Fintype.equivFin V e.1 ≠ Fintype.equivFin V e.2 := by
          exact fun h => heq ((Fintype.equivFin V).injective h)
        have hval : (Fintype.equivFin V e.1).val ≠
            (Fintype.equivFin V e.2).val := by
          intro h
          apply hfin
          exact Fin.ext h
        simp [hm, heq]
    · have hdiag : ¬(e.1 = e.2 ∧ (e.1, some e.2) ∈ S) := by
        rintro ⟨heq, hp⟩
        apply hm
        exact ⟨hp, by simpa [heq] using hp⟩
      simp [hm, hdiag]
  have hEL : Disjoint (equalPairs S) (lowerPairs S) := by
    rw [Finset.disjoint_left]
    intro e he hl
    simp [equalPairs] at he
    simp [lowerPairs] at hl
    have hrank : (Fintype.equivFin V e.1).val =
        (Fintype.equivFin V e.2).val :=
      congrArg (fun v => (Fintype.equivFin V v).val) he.1
    omega
  have hEU : Disjoint (equalPairs S ∪ lowerPairs S) (upperPairs S) := by
    rw [Finset.disjoint_left]
    intro e hel hu
    simp only [mem_union] at hel
    rcases hel with he | hl
    · simp [equalPairs] at he
      simp [upperPairs] at hu
      have hrank : (Fintype.equivFin V e.1).val =
          (Fintype.equivFin V e.2).val :=
        congrArg (fun v => (Fintype.equivFin V v).val) he.1
      omega
    · simp [lowerPairs] at hl
      simp [upperPairs] at hu
      omega
  rw [hdecomp, card_union_of_disjoint hEU, card_union_of_disjoint hEL,
    card_equal S hcopy, card_upper S]
  omega

/-- An odd set with paired copies has an odd number of defects. -/
theorem defects_odd (S : Finset (V × Option V)) (hodd : Odd S.card)
    (hcopy : ∀ a, ((a, none) ∈ S ↔ (a, some a) ∈ S)) :
    Odd (defects S).card := by
  have hset := card_set S
  have hports := card_ports S
  have hmutual := card_mutual S hcopy
  rcases hodd with ⟨k, hodd⟩
  refine ⟨k - (noneVertices S).card - (lowerPairs S).card, ?_⟩
  omega

#print axioms defects_odd

end
end FactorGadget
