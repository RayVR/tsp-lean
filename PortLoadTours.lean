import RailMatchingWalk
import PortQuotas

/-!
# Fixed tours with different bounds on the cap edges

One row gives one tour, independent of all prices.
Odd incidence at a port gives one traversal of the corresponding path.
All other paths have two traversals.
-/

namespace RailBridge.Subdivision

open Finset TSPRealTours RailMixture LineCore
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype V] [DecidableEq V] [Nontrivial V]
    {L : I → List V} {R : Equiv.Perm (I × Bool)} {k : ℕ}
    {f : J → I × Bool → ℕ} {B : I × Bool → ℕ}

/-- A quota on the rows and separate edge capacities give one list of tours.
The paths can have different lengths. A single city gives a path of length zero. -/
theorem port_load_tours (r : V)
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    (hj : Fintype.card J = 3*k)
    (he : ∀ j p, portBit R (f j) p = portBit R (f j) (p.1,false))
    (ho : ∀ i, 2*k ≤ portTotal R f i)
    (hc : ∀ j, Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < f j p))
    (hb : ∀ p, (∑ j, f j p) ≤ B p) :
    ∃ l : J → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) ≤
          4 * k * (∑ i, line c (L i)) +
          ∑ p, (B p : ℝ) * c (portCity r L p) (portCity r L (R p)) := by
  let a (j : J) (i : I) := 2 - portBit R (f j) (i,false)
  have hp (j i) : 0 < a j i := by
    unfold a portBit
    omega
  have ha (j p) : Even (a j p.1 + f j p + f j (R.symm p)) := by
    unfold a
    rw [← he j p,Nat.even_iff]
    unfold portBit
    omega
  have hcon (j) (g : I × Bool → Bool)
      (hg : ∀ i, 0 < a j i → g (i,false) = g (i,true))
      (hf : ∀ p, 0 < f j p → g p = g (R p)) (p q) : g p = g q := by
    have hh (t : I × Bool) : g t = g (t.1,false) := by
      rcases t with ⟨i,b⟩
      cases b
      · rfl
      exact (hg i (hp j i)).symm
    rw [hh p,hh q]
    apply hc j (fun i => g (i,false))
    exact fun t ht => (hh t).symm.trans ((hf t (mem_filter.mp ht).2).trans (hh (R t)))
  choose l hl hcost using fun j => tour_of_steps r hcover hL (a j) (f j)
    (fun e => a j e.1) (ha j) (fun _ => rfl) (fun _ => id)
    (fun e _ _ hz => False.elim ((hp j e.1).ne' hz)) (hcon j)
  have hload (i) : (∑ j, a j i) ≤ 4*k := by
    have hs : (∑ j, a j i) + portTotal R f i = ∑ _ : J, 2 := by
      rw [portTotal,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold a portBit
      omega
    rw [sum_const,smul_eq_mul,card_univ,hj] at hs
    have := ho i
    omega
  refine ⟨l,hl,?_⟩
  intro c hs hz hn ht
  apply (sum_le_sum fun j _ => hcost j c hs hz ht).trans
  rw [sum_add_distrib,sum_comm,sum_comm (s := univ) (t := (univ : Finset (I × Bool)))]
  apply add_le_add
  · have hh := sum_railEdges L c univ
    simp only [mem_univ,if_true] at hh
    rw [← hh,mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_mul,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hload e.1) (hn _ _)
  refine sum_le_sum fun p _ => ?_
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb p)) (hn _ _)

#print axioms port_load_tours

end
end RailBridge.Subdivision
