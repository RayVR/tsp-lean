import QuarticFactors
import GateFacts
import GateMono
import GateOdd

/-!
# Minimum connector prices

An even coloring needs repairs of price 15 or more.
If each red degree is two, the lower bound increases to 48.
The other two price vectors give lower bounds for all distributions of repairs.
-/

namespace GateRing
open Finset RailBridge

variable {T H : Finset E}

private theorem add_cells {w : E → ℕ} {n : ℕ} (hc : ∀ i, n ≤ spend w H i) :
    3 * n ≤ ∑ e ∈ H, w e := by
  rw [spend_total]
  simpa [I] using sum_le_sum (s := univ) (fun i _ => hc i)

theorem even_lower (he : EvenState edge T)
    (ht : Connected edge (T ∪ H)) (hb : Connected edge (Tᶜ ∪ H)) :
    15 ≤ ∑ e ∈ H, price e ∧ 105 ≤ ∑ e ∈ H, evenPrice e := by
  rcases gate_cases he with ⟨hg,ha⟩ | hp
  · obtain ⟨hw,_,hd,_⟩ := even_gates ht hb hg ha
    exact ⟨le_trans (by decide) hw, hd⟩
  · have hc (i : I) : 5 ≤ spend price H i ∧ 35 ≤ spend evenPrice H i := by
      obtain ⟨s,hs⟩ := hp i
      obtain ⟨h1,h2,_⟩ := path_charge ht hb i s hs
      exact ⟨h1,h2⟩
    exact ⟨add_cells (fun i => (hc i).1), add_cells (fun i => (hc i).2)⟩

theorem factors_lower (hf : Factor T)
    (ht : Connected edge (T ∪ H)) (hb : Connected edge (Tᶜ ∪ H)) :
    48 ≤ ∑ e ∈ H, price e ∧ 24 ≤ ∑ e ∈ H, factorPrice e ∧ 7 ≤ H.card := by
  rcases gate_cases (evenState_of_deg_two (g := edge) hf) with ⟨hg,ha⟩ | hp
  · obtain ⟨hw,hd,_,hn⟩ := even_gates ht hb hg ha
    exact ⟨hw,hd,hn⟩
  · have hc (i : I) : 16 ≤ spend price H i ∧ 8 ≤ spend factorPrice H i ∧
        5 ≤ spend (fun _ => 1) H i := by
      obtain ⟨s,hs⟩ := hp i
      obtain ⟨_,_,hn,h⟩ := path_charge ht hb i s hs
      exact ⟨(h hf).1,(h hf).2,hn⟩
    have hn : 15 ≤ H.card := by simpa using add_cells (fun i => (hc i).2.2)
    exact ⟨add_cells (fun i => (hc i).1), add_cells (fun i => (hc i).2.1), by omega⟩

#print axioms even_lower
#print axioms factors_lower

end GateRing
