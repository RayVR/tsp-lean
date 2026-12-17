import CrownCount
import CrownCertificate
import CrownSemicircle
import CrownSpan
import FiberValue

/-!
# Cut parity implies the crown inequalities

Each semicircle cut separates the ends of all diameters.
For other edges the number of these cuts is equal to the arc length. Two different
semicircles give a proper cut of the diameters.
-/

namespace Crown
open Finset FractionalCuts CutObjectives
noncomputable section

variable {k : ℕ} {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ} {f : V → Cell k}

private theorem cell_change (u v : Cell k) :
    (if u = v then (0 : ℝ) else 1) = diameter u v + different u v := by
  by_cases ha : u.1 = v.1
  · by_cases hb : u.2 = v.2
    · rw [Prod.ext ha hb]
      simp [diameter,different]
    · have hn : u ≠ v := fun h => hb (congrArg Prod.snd h)
      simp [diameter,different,ha,hb,hn]
  · have hn : u ≠ v := fun h => ha (congrArg Prod.fst h)
    simp [diameter,different,ha,hn]

private theorem span_change (u v : Cell k) :
    (span u v : ℝ) = rest u v + 2*(k : ℝ)*diameter u v + different u v := by
  by_cases ha : u.1 = v.1
  · by_cases hb : u.2 = v.2 <;> simp [span,ha,hb,rest,diameter,different,Nat.dist]
  · simp [rest,diameter,different,ha]

private theorem price_change (u v : Cell k) :
    price u v = (2*(k : ℝ)-2) * (if u = v then (0 : ℝ) else 1) +
      (2*(k : ℝ)-3) * different u v + rest u v := by
  rw [cell_change]
  by_cases ha : u.1 = v.1
  · by_cases hb : u.2 = v.2 <;> simp [price,rest,diameter,different,ha,hb]
  · simp [price,rest,diameter,different,ha]
    ring

/-- Each cell can contain one or more vertices. -/
theorem valid (hk : 2 ≤ k) (hf : Function.Surjective f) (hx : SubtourFeasible x)
    (he : ∀ S : Finset V, ∃ l : ℕ, cutWeight x S = 2 * (l : ℝ)) :
    target k ≤ objective (fun u v => price (f u) (f v)) x := by
  haveI : Nontrivial (Fin (2*k)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hf' : Function.Surjective (fun u => (f u).1) := fun i => by
    obtain ⟨v,hv⟩ := hf (i,false)
    exact ⟨v,by simp [hv]⟩
  obtain ⟨e,he',hE⟩ := fiber_value hx he hf
  obtain ⟨c,hc',hC⟩ := fiber_value hx he hf'
  rw [card_cells] at he'
  rw [Fintype.card_fin] at hc'
  change objective (fun u v => different (f u) (f v)) x = (c : ℝ) at hC
  choose q hq using fun i => he (semicircle f i)
  have hD : objective (fun u v => diameter (f u) (f v)) x = (e : ℝ) - c := by
    simp_rw [cell_change] at hE
    rw [objective_add,hC] at hE
    exact eq_sub_of_add_eq hE
  simp_rw [price_change]
  rw [objective_add,objective_add,objective_mul,objective_mul,hE,hC]
  apply count_bound hk he' hc' q
  · exact objective_nonneg_of_entries hx (fun _ _ => rest_nonneg _ _)
  · have hs : (∑ i, cutWeight x (semicircle f i)) =
        objective (fun u v => (span (f u) (f v) : ℝ)) x := by
      simp_rw [← objective_delta hx.symm,← semicircle_sum f]
      rw [objective_sum]
    simp_rw [hq,span_change] at hs
    rw [← mul_sum,objective_add,objective_add,objective_mul,hD,hC] at hs
    linarith only [hs]
  · intro i
    rw [← hD,← hq]
    exact diameter_le hx f i
  · intro i j hij
    rw [← hD,← hq,← hq]
    exact two_semicircles hx hf i j hij

theorem valid_tour [Nontrivial V] (hk : 2 ≤ k) (hf : Function.Surjective f)
    {r : V} {l : List V} (ht : TSPRealTours.IsTour r l) :
    target k ≤ TSPRealTours.pathCost (fun u v => price (f u) (f v)) r l r := by
  obtain ⟨x,hx,hcuts,hcost⟩ := tour_point ht
  have he : ∀ S, ∃ t : ℕ, cutWeight x S = 2 * (t : ℝ) := by
    intro S
    refine ⟨SelectedCutTours.up (fun v => decide (v ∈ S)) r l r, ?_⟩
    rw [hcuts S,SelectedCutTours.closed_crossing]
    norm_cast
  rw [← hcost _ (fun a b => price_symm _ _)]
  exact valid hk hf hx he

#print axioms valid
#print axioms valid_tour
end
end Crown
