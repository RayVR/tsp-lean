import HexagonEdges
import HexagonBits
import MatchingLabels

/-!
# Perfect matchings on cubic slots

A 3-edge-connected cubic graph gives a fractional perfect matching at weight 1/3.
Thus, a finite list of perfect matchings gives an equal count for each edge.
-/

namespace Hexagon

open Finset RailBridge

theorem Wiring.regular {V E : Type} [Fintype V] [Fintype E]
    (w : Wiring V E) (F : V → ℕ) :
    (∑ e, (F (w.ends e).1 + F (w.ends e).2)) = 3 * ∑ u, F u := by
  have h := w.slot_sum (fun u _ => F u)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum,
    Fintype.sum_bool] at h
  rw [h]
  refine sum_congr rfl fun e _ => ?_
  simp [Wiring.ends, add_comm]

theorem matching_law {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (F : J → Finset E),
      (∀ j v, ∃! i, w.edge v i ∈ F j) ∧
      ∀ e, 3 * (univ.filter fun j => e ∈ F j).card = Fintype.card J := by
  have hsub : FractionalCuts.SubtourFeasible (graphPoint 3 w.ends) :=
    graphPoint_feasible 3 (by decide) w.ends w.distinct w.regular hc
  have heven : Even (Fintype.card V) := by
    have hcard := w.regular (fun _ => 1)
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at hcard
    rw [Nat.even_iff]
    omega
  have hpt : OddMatching.Point (graphPoint 3 w.ends) :=
    OddMatching.of_subtour hsub heven
  obtain ⟨J, _, _, F, hcov, hfreq⟩ :=
    hpt.label_cover w.ends (by decide) w.distinct w.regular
  refine ⟨J, inferInstance, inferInstance, F, ?_, hfreq⟩
  intro j v
  obtain ⟨e, ⟨heF, hev⟩, huniq⟩ := hcov j v
  have hex : ∃ i, w.edge v i = e := by
    rcases hev with h1 | h2
    · exact ⟨(w.port (e, false)).2, by rw [← h1]; exact w.port_edge e false⟩
    · exact ⟨(w.port (e, true)).2, by rw [← h2]; exact w.port_edge e true⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, by dsimp; rwa [hi], fun k hk => ?_⟩
  have hinc : (w.ends (w.edge v k)).1 = v ∨ (w.ends (w.edge v k)).2 = v := by
    rcases hpk : w.port.symm (v, k) with ⟨e', s⟩
    have he' : w.edge v k = e' := by simp [Wiring.edge, hpk]
    have hport : w.port (e', s) = (v, k) := by rw [← hpk, Equiv.apply_symm_apply]
    rw [he']
    cases s
    · left
      simpa [Wiring.ends] using congrArg Prod.fst hport
    · right
      simpa [Wiring.ends] using congrArg Prod.fst hport
  have heq : w.edge v k = e := huniq (w.edge v k) ⟨hk, hinc⟩
  exact w.edge_injective v (heq.trans hi.symm)

#print axioms Wiring.regular
#print axioms matching_law

end Hexagon
