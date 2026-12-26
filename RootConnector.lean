import RootLaw
import RootRank
import RootRegular
import RootIncidence
import RootChildLaw
import TriangleSpacing
import ParityConnector
import ShoreSubstitution

/-!
# Root connector on a triangle graph

A uniform matching cover with balanced cross divisions gives a parity rule for each corner.
The three parity rules give a connector on the other labels.
A spaced triangle graph gives this cover and a connector.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

/-- The two cross divisions at each child need equal total weight over the cover. -/
theorem root_parity_rule {I : Type} [Fintype I] [DecidableEq I]
    {k : ℕ} {D : Fin (3 * k) → Finset I}
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card I)
    (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (s : Fin 3)
    (φ : Fin (3*k) × (I → Bool) → I → Bool)
    (hc : ∀ x, φ (x.1, fun i => !x.2 i) = fun i => !φ x i)
    (hzero : s = 0 → φ = Prod.snd)
    (hsign : ∀ i, i ≠ r → ∑ j, ∑ o, crossSign (D j) i
      (rootBit R (D j) r s (φ (j,o)) (i,false))
      (rootBit R (D j) r s (φ (j,o)) (i,true)) = 0)
    (ρ : Child r → Equiv.Perm (Fin 4)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (a : Ω → Pattern)
      (t : Ω → Child r → Pattern) (S : Ω → Finset (Inner R r)),
      ParityRule (openPorts R r hR htri ρ) (openWire R r ρ) s μ a t S := by
  have hdist := distinct_marks hR htri h3 hsize hd
  have hconn := (open_regular R r hR htri h3 ρ).2
  obtain ⟨a, ha, hap⟩ := root_law hk htri hd hfreq hdist r s φ hc hzero
  choose t₀ ht₀ htp using fun i : Child r =>
    root_child_law hk htri hd hfreq r s i.1 i.2 φ hc
      (by rw [Fintype.sum_prod_type]; exact hsign i.1 i.2)
  let t (x : Fin (3 * k) × (I → Bool)) (i : Child r) : Pattern :=
    Cycle.reorderPattern (ρ i) (t₀ i x)
  let S (x : Fin (3 * k) × (I → Bool)) : Finset (Inner R r) :=
    univ.filter fun p : Inner R r => rootBit R (D x.1) r s (φ x) p.1 = true
  refine ⟨Fin (3 * k) × (I → Bool), inferInstance, law, a, t, S, ?_⟩
  refine {
    nonneg := fun _ => by unfold law; positivity
    total := total_law hk
    root := ha
    outputs := fun i => ⟨corner 0, reorder_uniform (ht₀ i) (ρ i), corner_valid 0⟩
    half := ?_
    all_connected := hconn
    partition := open_rank R r hR htri h3 ρ hsize hk hd hfreq s φ hc
    even := ?_ }
  · intro b
    simpa [S] using balanced_mean hk
      (fun x => rootBit R (D x.1) r s (φ x) b.1)
      (fun x => by dsimp only; rw [hc x, root_compl])
  · intro x f
    have heven := root_incidence R r hR htri ρ (D x.1) s (φ x) (a x) (t x) (hap x)
      (fun i j => by
        dsimp only [t]
        rw [Cycle.reorderPattern_parity]
        exact htp i x j) f
    simpa [S] using heven

/-- A uniform matching cover with separation gives a connector on the other labels. -/
theorem root_connector_of_cover {I : Type} [Fintype I] [DecidableEq I]
    {k : ℕ} {D : Fin (3 * k) → Finset I}
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card I)
    (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hsep : ∀ i, i ≠ r → ∀ j, r ∉ D j → i ∉ D j → separate R (D j) r i)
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
  apply connector_of_parity_rules
  intro s
  refine root_parity_rule R r hR htri h3 hsize hk hd hfreq s Prod.snd
    (fun _ => rfl) (fun _ => rfl) ?_ ρ
  intro i hi
  exact sum_eq_zero fun j _ => separate_sign (hd j) r s i
    (distinct_marks hR htri h3 hsize hd j i) (fun _ => hsep i hi j)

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
    (ρ : Child r → Equiv.Perm (Fin 4)) :
    Connector (openPorts R r hR htri ρ) (openWire R r ρ) := by
  obtain ⟨k, hk, D, hd, hfreq⟩ :=
    exists_matching_cover R hR (four_of_min_cut htri h3 (by decide)) htri
  exact root_connector_of_cover R r hR htri h3 hsize hk hd hfreq
    (fun i hi j hr hiD => hspace.sep (hd j) hi hr hiD) ρ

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
    (ρ : Child r → Equiv.Perm (Fin 4))
    (hs : ∀ i, Shore (g i) (a i)) :
    Shore (join g a (openWire R r ρ)) (locate a ∘ openPorts R r hR htri ρ) :=
  (root_connector R r hR htri h3 hsize hspace ρ).substitute hs

#print axioms root_parity_rule
#print axioms root_connector_of_cover
#print axioms root_connector
#print axioms root_shore

end
end CutParityLaw.Triangles
