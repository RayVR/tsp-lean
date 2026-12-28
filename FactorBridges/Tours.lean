import FactorBridges.Walks
import TurnMix.Changes
import PortLoadTours

/-!
# Three tours with an alternating factor

Take one of the two alternating classes on each cap circuit.
The selected edges must have at most three components after path contraction.
The length of each path can be zero.
-/

namespace RailBridge.FactorBridges
open Finset Uniform Paired Subdivision Subdivision.LineCore Chords
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}
    {A : Finset (I × Bool)}

theorem alternating_degree (hR : ∀ p, p.1 ≠ (R p).1)
    (ha : ∀ p, p ∈ A ↔ R p ∉ A) :
    ∀ v, (A ∩ star (edge R) v).card = 2 := by
  let b (e : I × Bool) : ℕ := if e ∈ A then 1 else 0
  have hs (p) : ∑ e ∈ side R p, b e = 1 := by
    rw [side_sum_symm hR]
    have h := ha (R.symm p)
    rw [Equiv.apply_symm_apply] at h
    by_cases he : p ∈ A <;> simp [b,h,he]
  intro v
  obtain ⟨_,_,hd,hu,_⟩ := LineCore.split hR v
  have hh : ∑ e ∈ incident R v, b e = 2 := by rw [← hu,sum_union hd,hs,hs]
  unfold edge
  rw [rotation_star hR,inter_comm,← filter_mem_eq_inter,card_filter]
  exact hh

/-- The cut condition is on the contracted graph. Each prescribed turn
changes parity twice and each edge occurs twice in total. -/
theorem three_rows (hn : 4 ≤ Fintype.card I) (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (h6 : SixCuts (edge R))
    (ha : ∀ p, p ∈ A ↔ R p ∉ A) (hr : repairRank (edge R) A univ ≤ 2) :
    ∃ f : Fin (3*1) → I × Bool → ℕ,
      SplitRows R 2 f ∧ (∀ i, portTotal R f i = 2) ∧ ∀ p, ∑ j, f j p = 2 := by
  obtain ⟨f,he,hc,hu,hb,ho⟩ := three_walks hg hn hR h6 (alternating_degree hR ha) hr
  obtain ⟨hf,ht⟩ := FactorSwap.split_of_turns (m := 1) (f := f) hR he hc hu
    (fun p => (hb p).le) (fun v => ho (v,false) (R.symm (v,false)) (by
      have h := ha (R.symm (v,false))
      rw [Equiv.apply_symm_apply] at h
      tauto))
  exact ⟨f,hf,ht,hb⟩

theorem three_changes (hn : 4 ≤ Fintype.card I) (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (h6 : SixCuts (edge R))
    (ha : ∀ p, p ∈ A ↔ R p ∉ A) (hr : repairRank (edge R) A univ ≤ 2) (h : Single R) :
    ∃ D : Fin 3 → Finset I,
      (∀ i, (univ.filter fun j => i ∈ D j).card = 2) ∧
      ∀ U, Columns R U → ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
        (∑ j, cheaper R U w (D j)) ≤ 2 * ∑ p, w p := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨f,hf,ht,hb⟩ := three_rows hn hR hg h6 ha hr
  obtain ⟨D,hd,hw⟩ := FactorSwap.changes_with_load (m := 1) hR hf ht
    (B := fun _ => 2) (fun p => (hb p).le) h
  exact ⟨D,hd,fun U hu w hp => by simpa only [Nat.cast_ofNat,← mul_sum] using hw U hu w hp⟩

open TSPRealTours RailMixture FractionalCuts

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {L : I → List V}

/-- Three fixed tours work simultaneously for all symmetric metrics. -/
theorem three_tours (hn : 4 ≤ Fintype.card I) (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (h6 : SixCuts (edge R))
    (ha : ∀ p, p ∈ A ↔ R p ∉ A) (hr : repairRank (edge R) A univ ≤ 2)
    (r : V) (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    {x : V → V → ℝ} (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    ∃ l : Fin 3 → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) ≤ 4 * objective c x := by
  obtain ⟨f,hf,ht,hb⟩ := three_rows hn hR hg h6 ha hr
  have he (j p) : portBit R (f j) p = portBit R (f j) (p.1,false) := by
    obtain ⟨i,b⟩ := p
    cases b
    · rfl
    exact (hf.bits hR j i).symm
  obtain ⟨l,hl,hcost⟩ := port_load_tours (k := 1) (B := fun _ => 2) r hcover hL
    (Fintype.card_fin _) he (fun i => (ht i).ge) hf.2.2.1 (fun p => (hb p).le)
  refine ⟨l,hl,fun c hs hz hc htri => ?_⟩
  apply (hcost c hs hz hc htri).trans
  rw [hv c hs]
  simp only [portSum,Nat.cast_one,Nat.cast_ofNat,← mul_sum]
  exact le_of_eq (by ring)

#print axioms three_rows
#print axioms three_changes
#print axioms three_tours


end
end RailBridge.FactorBridges
