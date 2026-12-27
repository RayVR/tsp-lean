import TurnJoins.Erase

/-!
# One list of complementary pairs with an edge allowance

A reference factor determines all six counts of changes at a vertex.
The colors live on the full graph. A second graph describes where
the connectors must work. It can omit the root.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] {m : ℕ}
    {h : E → W × W} {x : J → E → Bool}

/-- The two ranks before the integral choice of connectors. -/
def pairCost (h : E → W × W) (x : E → Bool) (P : Finset E) :=
  ∑ b : Bool, repairRank h (color x b) P

/-- A common list of even colors. The two counts of changes are
800 and 680 for each 1200 pairs. -/
structure TurnList (g : E → V × V) (X : Finset E) (m : ℕ) (x : J → E → Bool) : Prop where
  pos : 0 < m
  size : Fintype.card J = 1200*m
  even : ∀ i, Parity g (x i)
  counts : ∀ v, ∀ a ∈ star g v, ∀ b ∈ star g v, a ≠ b →
    ∑ i, jump (x i a) (x i b) = (680 + 120 * jump (decide (a ∈ X)) (decide (b ∈ X))) * m

/-- Use the same capacity for the two colors together. -/
def FitsTurns (g : E → V × V) (X : Finset E) (h : E → W × W) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (m : ℕ) (x : J → E → Bool),
    TurnList g X m x ∧ ∀ P, (∑ i, pairCost h (x i) P) ≤ 199*m*P.card

theorem pairCost_eq [Nonempty V] (hc : Connected g univ) (Y P : Finset E) :
    (pairCost g (fun e => decide (e ∈ Y)) P : ℝ) = pairExcess g Pᶜ Y := by
  have h₁ : color (fun e => decide (e ∈ Y)) true = Y := by ext; simp [color]
  have h₂ : color (fun e => decide (e ∈ Y)) false = univ \ Y := by ext; simp [color]
  rw [pairCost,Fintype.sum_bool,h₁,h₂,pairExcess,parts_repair hc,parts_repair hc]
  push_cast
  ring

section Root

variable {a : E → Option V × Option V}

/-- The sum of the two ranks cannot increase on deletion of the root
if the full graph must pay for the four root edges. -/
theorem erase_pair_cost (ha : Quartic a) {y : E → Bool} (he : Parity a y)
    (r : V) (P : Finset E) :
    pairCost (interior a r) y P ≤ pairCost a y (P ∪ star a none) := by
  letI : Nonempty V := ⟨r⟩
  have hh (b : Bool) := erase_rank ha (even_color he ha b) r P
  have heq : (color y true ∩ star a none).card + (color y false ∩ star a none).card = 4 := by
    have h : color y false ∩ star a none = star a none \ color y true := by
      ext e
      simp [color,and_comm]
    rw [h,inter_comm,card_inter_add_card_sdiff,ha.degree]
  rw [pairCost,pairCost,Fintype.sum_bool,Fintype.sum_bool]
  have := hh true
  have := hh false
  omega

theorem TurnList.interior (ha : Quartic a) (ht : TurnList a X m x)
    (hc : ∀ P : Finset E, 5 ≤ P.card →
      ∑ j, pairCost a (x j) P ≤ 199*m*(P.card-4))
    (r : V) : FitsTurns a X (Paired.interior a r) := by
  refine ⟨J,inferInstance,m,x,ht,fun P => ?_⟩
  by_cases hs : P ⊆ star a none
  · have hh (j) (b : Bool) : repairRank (Paired.interior a r) (color (x j) b) P = 0 := by
      rw [repairRank_eq_zero_iff (interior_connected ha r)]
      intro f hf
      apply interior_connected ha r f
      intro e _
      by_cases he : e ∈ P
      · have h := hs he
        rcases hu : a e with ⟨_|v,_|w⟩ <;> simp [Paired.star,Paired.interior,hu] at h ⊢
      exact hf e (mem_union_right _ (mem_compl.mpr he))
    simp [pairCost,hh]
  have he := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_union_right (s₁ := P) (s₂ := star a none),fun h => hs (h.symm ▸ subset_union_left)⟩)
  have hh := card_union_le P (star a none)
  rw [ha.degree] at he hh
  exact (sum_le_sum (fun j _ => erase_pair_cost ha (ht.even j) r P)).trans
    ((hc _ he).trans (Nat.mul_le_mul_left _ (by omega)))

end Root

#print axioms erase_pair_cost
#print axioms TurnList.interior

end
end RailBridge.FactorSwap
