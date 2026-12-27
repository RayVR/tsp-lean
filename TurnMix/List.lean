import TurnMix.Sample

/-!
# All turns across one specified factor pair

The same list gives the repair budgets and all change counts.
At a vertex, either of the two partitions across the factor pair
can serve as the prescribed pairs of edges.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

omit [Fintype V] in
private theorem exact_changes [Nonempty (Coloring g)] {a b : E}
    (h : EvenState g X) (ha : a ∈ star g v) (hb : b ∈ star g v) (hx : a ∈ X) (hy : b ∉ X) :
    let f (S : Finset E) := (jump (decide (a ∈ S)) (decide (b ∈ S)) : ℝ)
    1/5 * (∑ A, cycleWeight g A * f A) + 1/10 * f X +
      7/10 * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ * f (firstPair k.val)) = 2/3 := by
  intro f
  have hu : 2 * (∑ x ∈ allCycles g, f (selected x)) = ((allCycles g).card : ℝ) := by
    unfold f
    exact_mod_cast even_half h hx hy
  have hc : 3 * (∑ k : Coloring g, f (firstPair k.val)) = 2 * (Fintype.card (Coloring g) : ℝ) := by
    unfold f
    exact_mod_cast coloring_thirds ha hb (fun he => hy (he ▸ hx))
  have hf : f X = 1 := by simp [f,hx,hy,jump]
  rw [sum_cycleWeight_mul,← mul_sum,hf]
  have h₁ : (∑ x ∈ allCycles g, f (selected x)) / ((allCycles g).card : ℝ) = 1/2 := by
    exact (div_eq_iff (by exact_mod_cast (card_allCycles_pos g).ne')).mpr (by linarith)
  have h₂ : (Fintype.card (Coloring g) : ℝ)⁻¹ * (∑ k : Coloring g, f (firstPair k.val)) = 2/3 := by
    rw [inv_mul_eq_div]
    exact (div_eq_iff (by positivity)).mpr (by linarith)
  rw [h₁,h₂]
  norm_num

theorem turn_list [Nonempty V] [Nonempty (Coloring g)] (hg : Quartic g) (hw : Ten.CutBound g)
    (hG : Girth g 6) (hX : Two g X) :
    ∃ (J : Type) (_ : Fintype J) (S : J → Finset E) (m : ℕ),
      m = (allCycles g).card * Fintype.card (Coloring g) ∧ 0 < m ∧
      Fintype.card J = 1200 * m ∧ (∀ j, EvenState g (S j)) ∧
      (∀ v a b, a ∈ star g v → b ∈ star g v → a ∈ X → b ∉ X →
        (∑ j, jump (decide (a ∈ S j)) (decide (b ∈ S j))) = 800*m) ∧
      ∀ D, (∑ j, pairExcess g D (S j)) ≤ 199 * (m : ℝ) * (univ \ D).card := by
  let m := (allCycles g).card * Fintype.card (Coloring g)
  obtain ⟨J,_,S,hJ,he,ht⟩ := turn_sample (hG.loopless (by decide)) hX
  refine ⟨J,inferInstance,S,m,rfl,Nat.mul_pos (card_allCycles_pos g) Fintype.card_pos,hJ,he,?_,?_⟩
  · intro v a b ha hb hx hy
    have h := ht (fun A => (jump (decide (a ∈ A)) (decide (b ∈ A)) : ℝ))
    have hh := exact_changes (evenState_of_deg_two hX) ha hb hx hy
    dsimp only at hh
    rw [hh] at h
    apply Nat.cast_injective (R := ℝ)
    unfold m
    push_cast
    rw [h]
    ring
  intro D
  rw [ht,complementary_mean (CycleMidpoint.quartic_even hg)]
  have h := mul_le_mul_of_nonneg_left (turn_price hg hw hG hX D)
    (show 0 ≤ 1200 * (m : ℝ) by positivity)
  unfold m at *
  push_cast at h ⊢
  linarith only [h]

#print axioms turn_list

end
end RailBridge.FactorSwap
