import PortLoadTours
import SixPortRows
import UnpairedPrices

/-!
# Eighteen fixed tours from three trees after contraction

The cap edges have separate total loads. Each cap outside the
contracted set has at most eleven uses. Each path has twenty-four.
The cost bound holds for all symmetric metrics with the same tours.
-/

namespace RailBridge.Chords

open Finset Paired Pairs Subdivision Subdivision.LineCore RailMixture TSPRealTours
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {K : Finset (I × Bool)}

/-- The alternating table can come from one circuit or from several even cycles. -/
theorem three_tree_rows (ha : Connected (edge R) univ) (hd : TripleDensity (edge R) K)
    {y : I × Bool → ZMod 2} (hy : ∀ p, Pairs.change R y p = 1) :
    ∃ f : Fin 18 → I × Bool → ℕ,
      (∀ j p, portBit R (f j) p = portBit R (f j) (p.1,false)) ∧
      (∀ i, portTotal R f i = 12) ∧
      (∀ j, Connected (edge R) (univ.filter fun p => 0 < f j p)) ∧
      (∀ j p, f j p ≤ 2) ∧
      ∀ p, (∑ j, f j p) ≤ 11 + (if p ∈ K then 16 else 0) := by
  obtain ⟨x,hx,hc⟩ := triple_density_flow ha hd
  obtain ⟨F,hF,_,hu⟩ := three_connections ha hd
  have hy' : balanced R y := fun i => (hy _).trans (hy _).symm
  choose g hg hq hcon hb hl using fun i =>
    six_port_rows (flow_balanced hx) hy' (fun _ => Or.inr (hy _)) hc (hF i)
  let e := (Fintype.equivFinOfCardEq (α := Fin 3 × Fin 3 × Bool)
    (show Fintype.card (Fin 3 × Fin 3 × Bool) = 18 by simp)).symm
  let f (j : Fin 3 × Fin 3 × Bool) := g j.1 j.2
  refine ⟨f ∘ e,fun j => hg _ _,?_,fun j => hcon _ _,fun j => hb _ _,?_⟩
  · intro i
    have hs := e.sum_comp (fun j => portBit R (f j) (i,false))
    rw [Fintype.sum_prod_type] at hs
    change (∑ j, portBit R (f (e j)) (i,false)) = 12
    rw [hs]
    change (∑ j, portTotal R (g j) i) = 12
    simp only [hq]
    decide
  intro p
  have hs := e.sum_comp (fun j => f j p)
  rw [Fintype.sum_prod_type] at hs
  simp only [Function.comp_apply,hs]
  apply (sum_le_sum (s := univ) fun j _ => hl j p).trans
  by_cases hp : p ∈ K
  · simp [hp]
  simp only [mem_union,hp,false_or,if_false,mul_zero,add_zero,sum_add_distrib,
    ← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have hm := hu p
  unfold copies at hm
  omega

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {L : I → List V}

/-- For a single circuit the tours are independent of all prices.
The excess over four thirds is at most the cost of sixteen copies of K
less one copy of all cap edges, divided by eighteen. -/
theorem three_tree_tours (r : V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) (hr : Single R) (hd : TripleDensity (edge R) K) :
    ∃ l : Fin 18 → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) ≤ 24 * (∑ i, line c (L i)) +
          11 * portSum r L R c + 16 * ∑ p ∈ K, c (portCity r L p) (portCity r L (R p)) := by
  obtain ⟨U,hU⟩ := hr.columns
  obtain ⟨f,he,ho,hc,_,hb⟩ := three_tree_rows hr.connected hd (alternate_change hU)
  obtain ⟨l,hl,hcost⟩ := port_load_tours (R := R) (k := 6) r hcover hL (by decide)
    he (fun i => (ho i).ge) hc hb
  refine ⟨l,hl,?_⟩
  intro c hs hz hn ht
  apply (hcost c hs hz hn ht).trans
  have heq : K = univ.filter (fun p => p ∈ K) := by ext; simp
  conv_rhs =>
    arg 2
    arg 2
    rw [heq,sum_filter]
  simp only [portSum,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ite,Nat.cast_zero,
    add_mul,ite_mul,zero_mul,sum_add_distrib,← mul_sum]
  simp only [← mul_ite_zero,← mul_sum]
  linarith only

#print axioms three_tree_rows
#print axioms three_tree_tours

end
end RailBridge.Chords
