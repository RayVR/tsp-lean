import SplitBridge
import SplitReadout
import ColorRule

/-!
# Parity laws at degree blocks of arbitrary size

Each of the three root laws extends to all the child ports.
The result gives the edge marginals and the parity of each cut.
A connected repair also needs the partition inequalities.
-/

namespace CutParityLaw

open Finset RailBridge

noncomputable section

/-- A degree block admits all three parity laws before the connectivity test. -/
theorem degree_parity {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hint : Function.Bijective (pinList u e))
    (hroot : Function.Injective (Prod.fst ∘ u))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hstrict : ∀ f : I → Bool, 2 ≤ (univ.filter fun i => f i = true).card →
      (∃ i, f i = false) → 4 < outlet (lower e) (Prod.fst ∘ u) f)
    (k : Fin 3) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (r : Ω → Pattern)
      (t : Ω → I → Pattern) (S : Ω → Finset B),
      (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧ Projects μ r (corner k) ∧
      (∀ i, ∃ w, Projects μ (fun x => t x i) w ∧
        Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2 / 3) ∧
      (∀ b, (∑ x, if b ∈ S x then μ x else 0) = 1 / 2) ∧
      Connected (lower e) univ ∧
      (∀ x (f : I × Fin 4 → Bool),
        Even ((∑ i, pins (t x i) (fun j => f (i,j))) +
          (crossing e (fun b => if b ∈ S x then 1 else 0) f + pins (r x) (f ∘ u)))) := by
  obtain ⟨Ω, hΩ, μ, Y, hμ, hs, he, hm⟩ := split_law hint hroot hreg hstrict k
  obtain ⟨r, t, hn, ht, hr, hout, hh, hp⟩ := split_samples hint k μ Y hμ hs he hm
  let S (x : Ω × Bool) := univ.filter fun b => (Y x.1 (.inl b) ^^ x.2) = true
  exact ⟨Ω × Bool, inferInstance, fun x => μ x.1 / 2, r, t, S,
    hn, ht, hr, hout, hh, regular_connected hreg,
    fun x => pin_balance_indicator hint (r x) (t x) (S x) (hp x).1 (hp x).2⟩

/-- In an obstruction, one corner fails the partition test for each split law.
The theorem `split_law` gives a distribution for that corner. -/
theorem Obstruction.split_partition_gap
    {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (h : Obstruction u e) :
    ∃ k : Fin 3, ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ)
      (Y : Ω → B ⊕ I ⊕ ↥(activeRoot k) → Bool),
      (∀ w, 0 ≤ μ w) → (∑ w, μ w = 1) →
      (∀ w v, Even ((univ.filter fun a =>
        dartSite (splitEdges u e k) a = v ∧ Y w a.1 = true).card)) →
      (∀ b, (∑ w, if Y w b then μ w else 0) = 2 / 3) →
      ¬ PartitionBounds (fun _ : Ω × Bool => lower e)
        (fun x => univ.filter fun b => (Y x.1 (.inl b) ^^ x.2) = true)
        (fun x => μ x.1 / 2) (fun _ => 1 / 12) := by
  have hn : ¬ ∀ k, HasRule u e k := h.failure (Equiv.refl _)
  obtain ⟨k, hk⟩ := not_forall.mp hn
  refine ⟨k, ?_⟩
  intro Ω hΩ μ Y hμ hs he hm hpart
  letI : Nonempty I := ⟨(u 0).1⟩
  obtain ⟨r, t, hw, ht, hr, hout, hh, hp⟩ := split_samples h.incidence k μ Y hμ hs he hm
  let S (x : Ω × Bool) := univ.filter fun b => (Y x.1 (.inl b) ^^ x.2) = true
  apply hk
  exact ParityRule.rule (μ := fun x : Ω × Bool => μ x.1 / 2) (r := r) (t := t) (S := S)
    ⟨hw, ht, hr, hout, hh, regular_connected h.regular, hpart,
     fun x => pin_balance_indicator h.incidence (r x) (t x) (S x) (hp x).1 (hp x).2⟩

#print axioms degree_parity
#print axioms Obstruction.split_partition_gap

end
end CutParityLaw
