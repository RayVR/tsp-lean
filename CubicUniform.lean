import CubicCharges
import IntegralLoads

/-!
# A common list of cubic walks

A walk for each nonnegative price gives one list with an upper bound on each edge load.
-/

namespace Hexagon

open Finset RailBridge

/-- The same walks meet all edge limits. -/
theorem Wiring.uniform_charged {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    (w : Wiring V E) (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    {k : ℕ} (hk : 4 ≤ k) (hb : w.charges k) :
    ∃ q : ℕ, 0 < q ∧ ∃ m : Fin (3*k*q) → E → ℕ,
      (∀ j, Walk w (m j) ∧ ∀ v, pair (m j ∘ w.edge v) ≠ none) ∧
      ∀ e, (∑ j, m j e) ≤ q * (2*k+4) := by
  classical
  let J := {m : E → Fin 3 // Walk w (fun e => (m e).val) ∧
    ∀ v, pair ((fun e => (m e).val) ∘ w.edge v) ≠ none}
  obtain ⟨q, hq, f, hf⟩ := uniform_load (3 * k) (by omega)
    (fun j : J => fun e => (j.val e).val) (fun _ => 2 * k + 4) (by
      intro c hn
      obtain ⟨m, hm, hs, hcost⟩ := Wiring.charged_walk w hc hk hb c hn
      refine ⟨⟨fun e => ⟨m e, Nat.lt_succ_of_le (hm.bound e)⟩, hm, hs⟩, ?_⟩
      rw [← mul_sum]
      push_cast
      exact hcost)
  exact ⟨q, hq, fun j e => ((f j).val e).val, fun j => (f j).property, hf⟩

#print axioms Wiring.uniform_charged

end Hexagon
