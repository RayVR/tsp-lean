import PortStars.OnePair

/-!
# Substitution preserves a distribution on complementary pairs

An edge of the old graph keeps its capacity. The internal edges
of each new block pay only the internal price of that block.
-/

namespace RailBridge.CycleMixture
open Finset Paired Uniform PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

private theorem mean_three {K : Type} [Fintype K] (p : K → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (d : K → Fin 3 → ℝ) (c : K → ℝ) (A B : ℝ)
    (h : ∀ i, 2 * (∑ j, d i j) ≤ 6 * c i + 6 * A)
    (hc : ∑ i, p i * c i ≤ B) :
    ∑ t : K × Fin 3, p t.1 / 3 * d t.1 t.2 ≤ A + B := by
  rw [Fintype.sum_prod_type]
  dsimp only
  have hi (i) : ∑ j, p i / 3 * d i j ≤ p i * c i + p i * A := by
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (h i) (hp i)]
  refine (sum_le_sum (s := univ) (fun i _ => hi i)).trans ?_
  rw [sum_add_distrib,← sum_mul,ht,one_mul,add_comm]
  exact add_le_add le_rfl hc

/-- The same type of certificate holds after expansion. The link capacities
are unchanged. Each internal price level can exempt one edge. -/
theorem PairBudget.expand [Nonempty V] {b : E → ℝ}
    (hq : PairBudget (linkGraph g l) (fun e => b e.val))
    (hg : Quartic g) (hl : Function.Surjective l) (hr : ∀ i, Responds g (block l i))
    (hb : ∀ i, ∀ P ⊆ inside g (block l i),
      ((P.card - 1 : ℕ) : ℝ) ≤ 6 * ∑ e ∈ P, b e) :
    PairBudget g b := by
  obtain ⟨K,_,p,X,hp,ht,he,hc⟩ := hq
  choose Y hy _hx hd using fun i => lift_one_pair hg hl hr (X i) (he i)
  refine ⟨K × Fin 3,inferInstance,fun t => p t.1 / 3,fun t => Y t.1 t.2,
    fun t => div_nonneg (hp _) (by norm_num),?_,fun t => hy _ _,fun D => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    rw [← mul_sum,← sum_div,ht]
    norm_num
  let P := univ \ D
  let R := P.subtype (· ∈ changes g l)
  have heq : Pᶜ = D := by ext; simp [P]
  have hprice : ∑ i, p i * pairExcess (linkGraph g l) Rᶜ (X i) ≤
      ∑ e ∈ P ∩ changes g l, b e := by
    have h := hc Rᶜ
    rw [show univ \ Rᶜ = R by ext; simp] at h
    exact h.trans_eq (link_sum g l P b)
  have hi := sum_le_sum (s := univ) fun i _ => hb i (inside g (block l i) ∩ P) inter_subset_left
  rw [← mul_sum] at hi
  change (∑ t : K × Fin 3, p t.1 / 3 * pairExcess g D (Y t.1 t.2)) ≤ ∑ e ∈ P, b e
  rw [← heq]
  refine le_trans (mean_three p hp ht (fun i j => pairExcess g Pᶜ (Y i j))
    (fun i => pairExcess (linkGraph g l) Rᶜ (X i)) _ _ ?_ hprice)
    (le_of_eq (internal_count g l P b))
  exact fun i => (hd i P).trans (add_le_add le_rfl hi)

#print axioms PairBudget.expand

end
end RailBridge.CycleMixture
