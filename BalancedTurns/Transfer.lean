import BalancedTurns.Degree

/-!
# Transfer the prescribed turns to the original edges

Composition with the new edge names preserves every local comparison.
It also preserves every repair allowance in the interior.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

open SixBlock

variable {S : Finset V} {c d e : E} {z : V → Bool}

variable {J : Type} [Fintype J] {m : ℕ} {x y : J → E → Bool}

omit [Fintype V] in
theorem FourLinks.turns (h : FourLinks g S a b c d) (r w : S)
    (hu : a ∈ X ↔ c ∈ X) (hv : b ∈ X ↔ d ∈ X)
    (hx : TurnList (closeLinks g S r a b c d) X m x)
    (he : ∀ j, ∀ e ∈ star g w.val, y j e = x j (linkName a b c d e)) :
    (∀ i, Even (∑ e ∈ star g w.val, (y i e).toNat)) ∧
    ∀ u ∈ star g w.val, ∀ v ∈ star g w.val, u ≠ v →
      ∑ i, jump (y i u) (y i v) = (680 + 120 * jump (decide (u ∈ X)) (decide (v ∈ X))) * m := by
  constructor
  · intro i
    have ht := hx.even i w
    rw [h.star_eq,sum_image (h.inject w)] at ht
    rwa [sum_congr rfl fun k hk => congrArg Bool.toNat (he i k hk)]
  intro u h₁ v h₂ hn
  have ht := hx.counts w
  rw [h.star_eq] at ht
  have hh := ht _ (mem_image_of_mem _ h₁) _ (mem_image_of_mem _ h₂)
    (fun eq => hn (h.inject w h₁ h₂ eq))
  simp only [link_factor hu hv] at hh
  simp_rw [fun j => he j u h₁,fun j => he j v h₂]
  exact hh

omit [Fintype V] in
theorem FourLinks.interior (h : FourLinks g S a b c d) (hs : Quartic (sideGraph g S))
    (r : S) (hp : ∀ P, (∑ j, pairCost (Paired.interior (sideGraph g S) r) (x j) P)
      ≤ 199*m*P.card) (P : Finset E) :
    ∑ j, pairCost (Paired.interior (sideGraph g S) r) (x j ∘ linkName a b c d) P
      ≤ 199*m*P.card := by
  refine le_trans (sum_le_sum fun j _ => interior_unchanged hs r (x j) _ ?_ P) (hp P)
  intro e he
  rw [links_at_root] at he
  simp [h.off he]

#print axioms FourLinks.turns


end
end RailBridge.FactorSwap
