import BalancedTurns.Color
import BalancedTurns.List
import BalancedTurns.Short

/-!
# One list after the removal of two edges

Select two edges with four distinct ends. Each original turn retains
its prescribed count. The two removed edges have a specified joint
law, and no fraction of their cost enters the internal budget.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

theorem exposed_pair [Nonempty V] (hg : Quartic g) (hw : Ten.CutBound g)
    (hk : Proper g k) (hG : Girth g 6) (hX : Two g X)
    (hc : ∀ (i : Duo) (A : Finset V), A.Nonempty → Closed g (factor k i) A → 8 ≤ A.card)
    (hd : k a ≠ k b) (hs : ∀ v, 3 ≤ (star g v \ {a,b}).card) :
    let m := (allCycles g).card * 6
    ∃ (J : Type) (_ : Fintype J) (x : J → E → Bool), TurnList g X m x ∧
      (∑ j, jump (x j a) (x j b)) = (680 + 120 * jump (decide (a ∈ X)) (decide (b ∈ X))) * m ∧
      ∀ P, (∑ j, openCost g (x j) {a,b} P) ≤ 199*m*P.card := by
  intro m
  obtain ⟨J,_,x,ht,he,hp⟩ := fixed_list hg hw hk hG hX hc
  have h₁ := he a b hd
  refine ⟨J,inferInstance,x,ht,h₁,?_⟩
  intro P
  by_cases hu : (P ∪ {a,b}).card ≤ 5
  · have hn : 6 ≤ (univ : Finset V).card :=
      hG.lower hX univ_nonempty (fun _ _ => by simp)
    rw [card_univ] at hn
    exact ht.short_open hg (by omega) hw hs hu
  have hr := sum_le_sum (s := univ) fun j _ => open_pair_cost hg (ht.even j) a b P
  rw [sum_add_distrib,h₁,sum_add_distrib,sum_const,card_univ,ht.size,smul_eq_mul,mul_one] at hr
  have h₂ := hp (P ∪ {a,b}) (by omega)
  have h₃ := card_union_le P ({a,b} : Finset E)
  rw [card_pair (show a ≠ b from fun e => hd (congrArg k e))] at h₃
  have h₄ := Nat.mul_le_mul_left (199*m) h₃
  rw [Nat.mul_add] at h₄
  have h₅ := Nat.mul_le_mul_right m (show 680 ≤
    680 + 120 * jump (decide (a ∈ X)) (decide (b ∈ X)) by omega)
  unfold m at *
  omega

/-- The reference factor and the two exposed edges can be specified
independently. The multiplier depends only on the graph. -/
theorem bipartite_exposed_pair [Nonempty V] (hg : Quartic g) (hw : Ten.CutBound g)
    {z : V → Bool} (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hG : Girth g 8)
    (hX : Two g X) (hab : a ≠ b) (hs : ∀ v, 3 ≤ (star g v \ {a,b}).card) :
    let m := (allCycles g).card * 6
    ∃ (J : Type) (_ : Fintype J) (x : J → E → Bool), TurnList g X m x ∧
      (∑ j, jump (x j a) (x j b)) = (680 + 120 * jump (decide (a ∈ X)) (decide (b ∈ X))) * m ∧
      ∀ P, (∑ j, openCost g (x j) {a,b} P) ≤ 199*m*P.card := by
  obtain ⟨k,hk,hd⟩ := separating_coloring hg hz hab
  have h₆ : Girth g 6 := fun A ha h => hG A ha (by omega)
  exact exposed_pair hg hw hk h₆ hX
    (fun i _ ha => hG.lower (factor_two (hG.loopless (by decide)) hk i) ha) hd hs

#print axioms exposed_pair
#print axioms bipartite_exposed_pair


end
end RailBridge.FactorSwap
