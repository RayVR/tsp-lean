import TripleLinks
import BridgePrice

/-!
# Circuits with paid bridges

Each triple has a matched edge and the switches at its ends.
Choose two links from each triple. Use the selected switches to connect
the circuits with the help of the selected bridges.
-/

namespace CircuitSwitch

open Finset
open scoped Classical

/-- The charge and one third of the local fee cover the passages and attachments. -/
theorem bridge_switch {V I R : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype R] [DecidableEq R] (r : I → Fin 4 → V) (a : R → V × V)
    (m : I → R) (hm : ∀ e, (univ.filter fun i => m i = e).card = 2)
    (h : ∀ f : V → Bool, Even (∑ i, ones (f ∘ r i)))
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → (∀ i, Even (ones (f ∘ r i))) →
      3 ≤ (univ.filter fun i => ¬Flat (f ∘ r i)).card +
        (univ.filter fun e => f (a e).1 ≠ f (a e).2).card)
    (p : I → Bool → ℝ) (c : I → ℝ) :
    ∃ (B : Finset R) (d : I → Bool),
      Joined r (fun e : ↥B => a e.val) d ∧
      (∑ i, p i (d i)) + (∑ i ∈ univ.filter (fun i => m i ∈ B), if d i then c i else 0) ≤
        ∑ i, (charge (p i false) (p i true) + 1/3 * c i) := by
  let b : I → Bool := fun i => prefer (p i) (c i)
  let S := freePairs R I
  have hpairs (g : V → Bool) :
      (∀ i, Pairs (b i) (g ∘ r i)) ↔ ∀ z ∈ S, g (ends r a b z).1 = g (ends r a b z).2 :=
    ⟨fun hp z hz => match z with
      | .inr (.inl (i, false)) =>
          (honors_iff (r := r) (e := Empty.elim)).mp ⟨fun x => x.elim, hp⟩
            (.inr (.inl (i, false))) (by simp [base])
      | .inr (.inl (i, true)) =>
          (honors_iff (r := r) (e := Empty.elim)).mp ⟨fun x => x.elim, hp⟩
            (.inr (.inl (i, true))) (by simp [base])
      | .inl _ | .inr (.inr _) => by simp [S, freePairs] at hz,
    fun hS => ((honors_iff (r := r) (e := Empty.elim)).mpr fun z hz => match z with
      | .inl e => e.elim
      | .inr (.inl (i, false)) => hS (.inr (.inl (i, false))) (by simp [S, freePairs])
      | .inr (.inl (i, true)) => hS (.inr (.inl (i, true))) (by simp [S, freePairs])
      | .inr (.inr _) => by simp [base] at hz).2⟩
  obtain ⟨B, T, hcover, hconn, hprice⟩ := triple_links (ends r a b) m hm
    (fun i => switchRate (p i) (c i)) (fun i => bridgeRate (p i) (c i)) fun g hne hS => by
      have hp := (hpairs g).mpr hS
      have h3 := hc g hne fun i => (hp i).even
      rw [show (univ.filter fun i => ¬Flat (g ∘ r i)) =
          univ.filter fun i => g (r i 0) ≠ g (r i 2) from
        filter_congr fun i _ => not_congr (hp i).flat_iff] at h3
      simp only [card_filter, Links, Fintype.sum_sum_type] at h3 ⊢
      apply h3.trans
      rw [add_comm]
      exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  obtain ⟨d, hd, ho⟩ := Balanced.merge (r := r) (e := fun e : ↥B => a e.val)
    (fun f _ => h f) T b fun f hf hT =>
      hconn f ((hpairs f).mp hf.2) (fun e he => hf.1 ⟨e, he⟩)
        (fun i hi => (hT i hi).2.1)
  exact ⟨B, d, hd, bridge_cost B T m p c d ho hcover hprice⟩

#print axioms bridge_switch

end CircuitSwitch
