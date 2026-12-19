import PartSubstitution
import PartDegree
import TwoChildren

/-!
# A degree block without a local rule

Use a smallest tight subset without a certificate.
Select a partition with a minimum number of proper tight parts.
Each part has a response. The binary step excludes a partition with two parts.
-/
namespace CutParityLaw

open Finset RailBridge

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V} {S : Finset V}
    {P : Finpartition S}

variable {I B : Type} [Fintype I] [Fintype B]

/-- No order of the four root edges gives a valid rule for this degree block. -/
structure Obstruction (u : Fin 4 → I × Fin 4)
    (e : B → (I × Fin 4) × (I × Fin 4)) : Prop where
  size : 3 ≤ Fintype.card I
  incidence : Function.Bijective (pinList u e)
  regular : RegularShore (lower e) (Prod.fst ∘ u)
  strict : ∀ f : I → Bool, 2 ≤ (univ.filter fun i => f i = true).card →
    (∃ i, f i = false) → 4 < outlet (lower e) (Prod.fst ∘ u) f
  failure : ∀ σ : Equiv.Perm (Fin 4), ¬ Connector (u ∘ σ) e

/-- Proper tight parts with no proper tight union of two or more parts. -/
def TightParts (g : E → V × V) (P : Finpartition S) : Prop :=
  (∀ A ∈ P.parts, (rim g A).card = 4 ∧ A ⊂ S) ∧
    ∀ Q : Finset (Finset V), Q ⊂ P.parts → 2 ≤ Q.card → (rim g (Q.biUnion id)).card ≠ 4

theorem obstruction_of_minimal (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hv : ∀ v, (rim g {v}).card = 4)
    (hc : ∀ T : Finset V, T ⊆ S → T.Nonempty → 4 ≤ (rim g T).card)
    (hs : (rim g S).card = 4) (hn : ¬ OrderedShore g S)
    (hmin : ∀ T : Finset V, T ⊂ S → (rim g T).card = 4 → OrderedShore g T) :
    ∃ P : Finpartition S, TightParts g P ∧
      ∃ (r : Fin 4 ≃ ↥(rim g S)) (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)),
        (∀ i : P.parts, Shore (core g i) (near g i ∘ d i)) ∧
          Obstruction (parentEnd r d) (partLink d) := by
  have hs' : 2 ≤ S.card := by
    by_contra! h
    have hx : S.card = 0 ∨ S.card = 1 := by omega
    rcases hx with he|he
    · rw [card_eq_zero.mp he] at hs
      simp [rim] at hs
    obtain ⟨v,rfl⟩ := card_eq_one.mp he
    exact hn (OrderedShore.one hl v (hv v))
  obtain ⟨P,hP,hA,hq⟩ := proper_partition (fun T => (rim g T).card = 4) hv hs'
  let r : Fin 4 ≃ ↥(rim g S) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hs])
  have hr := part_regular r P hc (fun A h => (hA A h).1)
  have ht := part_strict r P hr hq
  have hchild (i : P.parts) : OrderedShore g i :=
    hmin i (hA i i.property).2 (hA i i.property).1
  unfold OrderedShore at hchild
  choose d hd using hchild
  have hu := part_pins r d
  have hn' (σ : Equiv.Perm (Fin 4)) (hw : Connector (parentEnd r d ∘ σ) (partLink d)) :=
    hn (ordered_of_connector r d hd σ hw)
  refine ⟨P,⟨hA,hq⟩,r,d,hd,?_,hu,hr,ht,hn'⟩
  by_contra! h
  have h₂ : Fintype.card P.parts = 2 := by rw [Fintype.card_coe] at h ⊢; omega
  obtain ⟨σ,hw⟩ := two_children h₂ hu hr.loopless
  exact hn' σ hw

#print axioms obstruction_of_minimal

end
end CutParityLaw
