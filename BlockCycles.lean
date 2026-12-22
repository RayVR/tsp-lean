import CorePetersen
import CoreVisits
import StripeConnect
import CycleTours

/-!
# Hamiltonian cycles in the cubic networks

In a loopless graph a connected spanning edge set of degree two is a Hamiltonian cycle.
Each Hamiltonian cycle of a network gives one on its core.
One cycle of the core gives two complementary Hamiltonian cycles of the network.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch
noncomputable section

def SpanningCycle {V D : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (g : D → V × V) (T : Finset D) : Prop :=
  Connected g T ∧ ∀ v, (T ∩ star g v).card = 2

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {d : B × Fin 3 ≃ E × Bool}

theorem project_cycle (hd : Distinct d) {T : Finset (B × Link)}
    (h : SpanningCycle (network d piece) T) :
    ∃ A, SpanningCycle (cable d) A := by
  let x := fun e => if e ∈ T then (1 : ℕ) else 0
  have hdeg (v) : (∑ e ∈ star (network d piece) v, x e) = 2 := by
    rw [← h.2 v,inter_comm,← filter_mem_eq_inter,card_eq_sum_ones,sum_filter]
  have ht : (univ.filter fun e => 0 < x e) = T := by
    ext e
    by_cases he : e ∈ T <;> simp [x,he]
  apply cycle_of_single_visits hd (x := x)
  · rw [ht]
    exact h.1
  · exact fun v => by rw [hdeg]; decide
  · exact fun e => (hdeg _).le

theorem cycle_pair (hd : Distinct d) {A : Finset E} (h : SpanningCycle (cable d) A) :
    ∃ T, SpanningCycle (network d piece) T ∧ SpanningCycle (network d piece) Tᶜ := by
  have he (b) : Even (A ∩ star (cable d) b).card := by rw [h.2]; decide
  have hc : Connected (cable d) (A ∪ ∅) := by simpa using h.1
  have hcycle (c : Bool) : SpanningCycle (network d piece) (color (stripes d A) c) := by
    refine ⟨?_,stripes_degree hd he c⟩
    simpa [extra] using stripe_connect hd he hc c false
  have hf : (color (stripes d A) false)ᶜ = color (stripes d A) true := by
    ext e
    simp [color]
  exact ⟨_,hcycle false,hf.symm ▸ hcycle true⟩

/-- The Hamiltonian criterion needs no cut assumption on the core. -/
theorem hamiltonian_iff (hd : Distinct d) :
    (∃ T, SpanningCycle (network d piece) T) ↔ ∃ A, SpanningCycle (cable d) A := by
  constructor
  · rintro ⟨T,hT⟩
    exact project_cycle hd hT
  rintro ⟨A,hA⟩
  obtain ⟨T,hT,_⟩ := cycle_pair hd hA
  exact ⟨T,hT⟩

/-- The graph with 95 vertices has no Hamiltonian cycle. -/
theorem no_network_cycle : ¬ ∃ T, SpanningCycle graph T := by
  intro h
  exact petersen_no_cycle ((hamiltonian_iff incidence_distinct).mp h)

open FractionalCuts TSPRealTours in
/-- The same two tours give exact equality for all symmetric tables with zero diagonal. -/
theorem exact_pair [Nonempty B] (hd : Distinct d) {A : Finset E}
    (h : SpanningCycle (cable d) A) (r : E ⊕ (B × Fin 8)) :
    ∃ l : Bool → List (E ⊕ (B × Fin 8)), (∀ b, IsTour r (l b)) ∧
      ∀ c : (E ⊕ (B × Fin 8)) → (E ⊕ (B × Fin 8)) → ℝ,
        (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        objective c (graphPoint 4 (network d piece)) =
          (pathCost c r (l false) r + pathCost c r (l true) r) / 2 := by
  let b := Classical.choice (inferInstance : Nonempty B)
  letI : Nontrivial (E ⊕ (B × Fin 8)) := ⟨.inr (b,0),.inr (b,1),by simp⟩
  obtain ⟨T,hT,hU⟩ := cycle_pair hd h
  exact cycle_pair_tours (network_loopless d hd) T hT.1 hU.1 hT.2 hU.2 r

#print axioms exact_pair
#print axioms project_cycle
#print axioms cycle_pair
#print axioms hamiltonian_iff
#print axioms no_network_cycle

end
end Petersen.Blocks
