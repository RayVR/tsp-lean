import RootLaw
import RootRank
import RootRegular
import RootIncidence
import RootChildLaw
import ParityConnector
import ShoreSubstitution

/-!
# Root connector on a spaced triangle graph

A spaced triangle graph gives a connector on the other labels.
Each child receives the uniform distribution on pairs in each port order.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

/-- The open graph at a spaced root label is a connector. -/
theorem root_connector {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card I)
    (hspace : Spaced R r)
    (hstrict : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      (∀ p, f p = true → remote R r p = true) →
      (∃ p q, f p = true ∧ f q = true ∧ ¬ Same R p q) →
      4 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (ρ : Child r → Equiv.Perm (Fin 4)) :
    Connector (openPorts R r hR htri ρ) (openWire R r ρ) := by
  haveI : Nonempty (Child r) := by
    by_contra h
    have hall : (univ : Finset I) ⊆ {r} := by
      intro i _
      by_contra hir
      exact h ⟨⟨i, by simpa using hir⟩⟩
    have hcard := card_le_card hall
    simp only [card_univ, card_singleton] at hcard
    omega
  obtain ⟨k, hk, D, hd, hfreq⟩ :=
    exists_matching_cover R hR (four_of_three htri h3) htri
  have hdist := distinct_marks hR htri h3 hsize hd
  have hconn := (open_regular R r hR htri h3 ρ).2
  apply connector_of_parity_rules
  intro s
  obtain ⟨a, ha, hap⟩ := root_law hk htri hd hfreq hdist r s
  choose t₀ ht₀ htp using fun i : Child r =>
    root_child_law hk htri hd hfreq hdist r s i.1 i.2
      (fun j hr hi => hspace.sep (hd j) i.2 hr hi)
  let t (x : Fin (3 * k) × (I → Bool)) (i : Child r) : Pattern :=
    Cycle.reorderPattern (ρ i) (t₀ i x)
  let S (x : Fin (3 * k) × (I → Bool)) : Finset (Inner R r) :=
    univ.filter fun p : Inner R r => rootBit R (D x.1) r s x.2 p.1 = true
  refine ⟨Fin (3 * k) × (I → Bool), inferInstance, law, a, t, S, ?_⟩
  refine {
    nonneg := fun _ => by unfold law; positivity
    total := total_law hk
    root := ha
    outputs := fun i => ⟨corner 0, reorder_uniform (ht₀ i) (ρ i), corner_valid 0⟩
    half := ?_
    all_connected := hconn
    partition := open_rank R r hR htri hspace hstrict ρ hsize hk hd hfreq s
    even := ?_ }
  · intro b
    simpa [S] using balanced_mean hk
      (fun x => rootBit R (D x.1) r s x.2 b.1)
      (fun x => root_compl x.2 b.1)
  · intro x f
    have heven := root_incidence R r hR htri ρ (D x.1) s x.2 (a x) (t x) (hap x)
      (fun i j => by
        dsimp only [t]
        rw [Cycle.reorderPattern_parity]
        exact htp i x j) f
    simpa [S] using heven

/-- Each family of child shores in the root connector gives a shore. -/
theorem root_shore {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (r : I)
    {V E : Child r → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card I)
    (hspace : Spaced R r)
    (hstrict : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      (∀ p, f p = true → remote R r p = true) →
      (∃ p q, f p = true ∧ f q = true ∧ ¬ Same R p q) →
      4 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (ρ : Child r → Equiv.Perm (Fin 4))
    (hs : ∀ i, Shore (g i) (a i)) :
    Shore (join g a (openWire R r ρ)) (locate a ∘ openPorts R r hR htri ρ) :=
  (root_connector R r hR htri h3 hsize hspace hstrict ρ).substitute hs

#print axioms root_connector
#print axioms root_shore

end
end CutParityLaw.Triangles
