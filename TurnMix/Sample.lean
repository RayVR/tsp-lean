import TurnMix.Quota

/-!
# Equal weights for all three choices

Use one binary cycle and one proper coloring as the common index.
For each such index use 240 copies of the cycle, 120 copies of
the specified factor and 840 copies of the first two colors.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

omit [Fintype V] [DecidableEq V] in
private theorem cycle_support {x : E → ZMod 2} (hx : x ∈ allCycles g) :
    EvenState g (selected x) := by
  apply weight_even
  have hh : 0 < ((allCycles g).filter fun y => selected y = selected x).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  unfold cycleWeight
  have := card_allCycles_pos g
  positivity

theorem complementary_mean (he : EvenState g univ) (D : Finset E) :
    (∑ S, cycleWeight g S * pairExcess g D S) =
      2 * ∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1) := by
  let f (S : Finset E) := ((clusters g (S ∪ D) univ).parts.card : ℝ) - 1
  change (∑ S, cycleWeight g S * (f S + f (univ \ S))) = _
  rw [two_mul]
  simp only [mul_add,sum_add_distrib,opposite_mass he f]
  rfl

omit [DecidableEq V] in
theorem mixed_sample {K : Type} [Fintype K] [Nonempty K] {Y : K → Finset E}
    (hX : Two g X) (hY : ∀ k, Two g (Y k)) :
    ∃ (J : Type) (_ : Fintype J) (S : J → Finset E),
      Fintype.card J = 1200 * ((allCycles g).card * Fintype.card K) ∧
      (∀ j, EvenState g (S j)) ∧ ∀ f : Finset E → ℝ,
        (∑ j, f (S j)) = 1200 * ((allCycles g).card * (Fintype.card K : ℝ)) *
          (1/5 * (∑ A, cycleWeight g A * f A) + 1/10 * f X +
            7/10 * (∑ k : K, (Fintype.card K : ℝ)⁻¹ * f (Y k))) := by
  let J := (Fin 240 ⊕ Fin 120 ⊕ Fin 840) × ↥(allCycles g) × K
  let S (j : J) : Finset E :=
    Sum.elim (fun _ => selected j.2.1.val)
      (Sum.elim (fun _ => X) (fun _ => Y j.2.2)) j.1
  refine ⟨J,inferInstance,S,?_,?_,?_⟩
  · simp only [J,Fintype.card_prod,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,Nat.reduceAdd]
  · rintro ⟨j,x,k⟩
    rcases j with i|i|i
    · exact cycle_support x.property
    · exact evenState_of_deg_two hX
    exact evenState_of_deg_two (hY k)
  intro f
  have hu := card_allCycles_pos g
  have hc : 0 < Fintype.card K := Fintype.card_pos
  rw [sum_cycleWeight_mul,← mul_sum]
  simp only [J,Fintype.sum_prod_type,Fintype.sum_sum_type,S,Sum.elim_inl,Sum.elim_inr,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Fintype.card_coe,Nat.cast_ofNat]
  rw [← mul_sum,Finset.sum_coe_sort (allCycles g) (fun x => f (selected x))]
  field_simp
  ring

theorem turn_sample [Nonempty (Coloring g)] (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hX : Two g X) :
    ∃ (J : Type) (_ : Fintype J) (S : J → Finset E),
      Fintype.card J = 1200 * ((allCycles g).card * Fintype.card (Coloring g)) ∧
      (∀ j, EvenState g (S j)) ∧ ∀ f : Finset E → ℝ,
        (∑ j, f (S j)) = 1200 * ((allCycles g).card * (Fintype.card (Coloring g) : ℝ)) *
          (1/5 * (∑ A, cycleWeight g A * f A) + 1/10 * f X +
            7/10 * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ * f (firstPair k.val))) := by
  exact mixed_sample (Y := fun k : Coloring g => firstPair k.val) hX (fun k => first_two hl k.property)

#print axioms turn_sample

end
end RailBridge.FactorSwap
