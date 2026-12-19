import ChainCore
import PentagonMean
import FivePairs

/-!
# Five tight chains at an extreme point

In five blocks, a union with two or more blocks on each side has a pair on one side.
If no pair is tight at an extreme point, the quotient is the complete graph.
The twelve cycles then give a tour with a charge of four thirds only on internal edges.

For real weights a strict failure implies a failure at an extreme point with a tight pair.
All initial tight cuts and all initial zeros stay in force.
-/

namespace TightChain

open Finset FractionalCuts

variable {W : Fin 5 → Type} [∀ i, Fintype (W i)]
variable [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
variable {x c : (Σ i, W i) → (Σ i, W i) → ℝ}

/-- A strict pair cut condition suffices for all block unions on five blocks. -/
theorem five_strict_unions (hx : SubtourFeasible x)
    (hp : ∀ i j : Fin 5, i ≠ j → cutWeight x (armUnion W {i,j}) ≠ 2)
    (S : Finset (Fin 5)) (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card) :
    2 < cutWeight x (armUnion W S) := by
  have hpair (T : Finset (Fin 5)) (h : T.card = 2) : 2 < cutWeight x (armUnion W T) := by
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
    have hk : ({i,j} : Finset (Fin 5))ᶜ.Nonempty := by
      rw [← card_pos, card_compl, Fintype.card_fin, h]
      decide
    obtain ⟨k, hk⟩ := hk
    refine lt_of_le_of_ne (hx.subtour _ ?_ ?_) (hp i j hij).symm
    · exact ⟨⟨i, ⊤⟩, mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩⟩
    · intro he
      have hv : (⟨k, ⊤⟩ : Σ i, W i) ∈ armUnion W {i,j} := he.symm ▸ mem_univ _
      exact mem_compl.mp hk (mem_filter.mp hv).2
  by_cases h : S.card = 2
  · exact hpair S h
  · rw [← cutWeight_compl hx.symm (armUnion W S), armUnion_compl]
    apply hpair
    rw [card_compl, Fintype.card_fin] at hSc ⊢
    omega

/-- Only internal edges need more weight if no pair is tight at an extreme point. -/
theorem five_strict_extreme
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hp : ∀ i j : Fin 5, i ≠ j → cutWeight x (armUnion W {i,j}) ≠ 2)
    (r : Σ i, W i) (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ objective c x +
        (1 / 3 : ℝ) * ∑ i : Fin 5, (1 / 2 : ℝ) *
          ∑ u : W i, ∑ v : W i, c ⟨i,u⟩ ⟨i,v⟩ * x ⟨i,u⟩ ⟨i,v⟩ := by
  have hs := five_strict_unions hx.1 hp
  have hh := strict_union_half hx ht hs
  letI : ∀ i, Nontrivial (W i) := fun i => by
    obtain ⟨v,hv,_⟩ := strict_union_top (by decide) hx ht hs i
    exact ⟨v, ⊤, hv⟩
  letI : ∀ i, OrderBot (W i) := fun i =>
    { bot := univ.min' (univ_nonempty : (univ : Finset (W i)).Nonempty)
      bot_le := fun u => min'_le _ _ (mem_univ u) }
  exact pentagon_chains_four_thirds hx.1 ht hh
    (fun _ _ hij => bundleMass_eq_half_of_card_five (by decide) hx.1 ht hh hs hij)
    r hc h0 htri

/-- A strict failure on five blocks persists at an extreme point with a tight pair. -/
theorem five_failure_tight_pair (hx : SubtourFeasible x)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hgap : ∀ l, TSPRealTours.IsTour r l →
      (4 / 3 : ℝ) * objective c x < TSPRealTours.pathCost c r l r) :
    ∃ y ∈ Set.extremePoints ℝ {z | SubtourFeasible z},
      objective c y ≤ objective c x ∧
      (∀ u v, 0 < y u v → 0 < x u v) ∧
      (∀ T, cutWeight x T = 2 → cutWeight y T = 2) ∧
      (∃ i j : Fin 5, i ≠ j ∧ cutWeight y (armUnion W {i,j}) = 2) ∧
      ∀ l, TSPRealTours.IsTour r l →
        (4 / 3 : ℝ) * objective c y < TSPRealTours.pathCost c r l r := by
  obtain ⟨y, hy, hcost, hsup, hcut⟩ := extreme_on_support hx c
  have hty := fun i (w : W i) => hcut _ (ht i w)
  refine ⟨y, hy, hcost, hsup, hcut, ?_, fun l hl => by linarith [hgap l hl]⟩
  by_contra! hp
  obtain ⟨l, hl, hle⟩ := five_strict_extreme hy hty hp r hc h0 htri
  have hint :
      (∑ i : Fin 5, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * y ⟨i, u⟩ ⟨i, v⟩) ≤
        objective c y := by
    have hc_nonneg : ∀ u v, 0 ≤ c u v := fun u v => by linarith [h0 u, hc v u, htri u v u]
    have hfy : SubtourFeasible y := hy.1
    unfold objective
    rw [← Finset.mul_sum, Fintype.sum_sigma]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => ?_
    rw [Fintype.sum_sigma]
    exact Finset.single_le_sum
      (f := fun j : Fin 5 => ∑ v : W j, c ⟨i, u⟩ ⟨j, v⟩ * y ⟨i, u⟩ ⟨j, v⟩)
      (fun j _ => Finset.sum_nonneg fun v _ => mul_nonneg (hc_nonneg _ _) (hfy.nonneg _ _))
      (Finset.mem_univ i)
  linarith [hgap l hl]

#print axioms five_strict_unions
#print axioms five_strict_extreme
#print axioms five_failure_tight_pair

end TightChain
