import BalancedTurns.List

/-!
# The cost of two edge deletions

An even edge set loses at most one connection on deletion of two
edges. A loss requires that the set contain both edges. The sum
for complementary sets thus pays only for equal colors.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

/-- The two ranks after deletion of a set of edges. -/
def openCost (g : E → V × V) (x : E → Bool) (T P : Finset E) :=
  ∑ d : Bool, repairRank g (color x d \ T) (P ∪ T)

private theorem restore_equalities (he : EvenState g Y) (a b : E)
    {f : V → Bool} (hf : ∀ e ∈ Y \ {a,b}, f (g e).1 = f (g e).2)
    (ha : a ∈ Y ∧ b ∈ Y → f (g a).1 = f (g a).2) :
    ∀ e ∈ Y, f (g e).1 = f (g e).2 := by
  let U := univ.filter fun w => f w
  let M := Y ∩ border g U
  have hm (e) : e ∈ M ↔ e ∈ Y ∧ f (g e).1 ≠ f (g e).2 := by
    simp [M,U,mem_border]
  have hs : M ⊆ {a,b} := by
    intro e h
    obtain ⟨hy,hn⟩ := (hm e).mp h
    exact Classical.byContradiction fun hu => hn (hf e (mem_sdiff.mpr ⟨hy,hu⟩))
  intro e hy
  by_contra hn
  have hp := card_pos.mpr (show M.Nonempty from ⟨e,(hm e).mpr ⟨hy,hn⟩⟩)
  have ht : Even M.card := even_inter_border he U
  rw [Nat.even_iff] at ht
  have hh : ({a,b} : Finset E) ⊆ M :=
    (eq_of_subset_of_card_le hs ((card_insert_le a {b}).trans (by rw [card_singleton]; omega))).ge
  obtain ⟨h₁,h₂⟩ := (hm a).mp (hh (by simp))
  exact h₂ (ha ⟨h₁,((hm b).mp (hh (by simp))).1⟩)

theorem erase_two (hc : Connected g univ) (he : EvenState g Y) (a b : E) (P : Finset E) :
    repairRank g (Y \ {a,b}) P ≤ repairRank g Y P + if a ∈ Y ∧ b ∈ Y then 1 else 0 := by
  obtain ⟨F,hF,hfee⟩ := fee_attained (w := fun _ => 1) (X := Y ∪ Pᶜ) hc
  have hcost : repairRank g Y P = F.card := by
    rw [← repairRank_eq_fee hc] at hfee
    simpa using hfee
  let T : Finset E := if a ∈ Y ∧ b ∈ Y then {a} else ∅
  have hh : Connected g ((Y \ {a,b}) ∪ ((F ∪ T) ∪ Pᶜ)) := by
    intro f hf
    apply hF f
    have hm : ∀ e ∈ Y, f (g e).1 = f (g e).2 :=
      restore_equalities he a b (fun e hh => hf e (mem_union_left _ hh))
        (fun h => hf a (by simp [T,h]))
    intro e h
    rcases mem_union.mp h with hx | hx
    · exact (mem_union.mp hx).elim (hm e) fun hp => hf e (by simp [hp])
    exact hf e (by simp [hx])
  refine (repair_rank_le hc hh P).trans ?_
  rw [hcost,union_inter_distrib_right,show Pᶜ ∩ P = ∅ by ext; simp,union_empty]
  apply (card_le_card inter_subset_left).trans
  apply (card_union_le _ _).trans
  unfold T
  split <;> simp [*]

theorem open_pair_cost (hg : Quartic g) {x : E → Bool} (he : Parity g x)
    (a b : E) (P : Finset E) :
    openCost g x {a,b} P + jump (x a) (x b) ≤ pairCost g x (P ∪ {a,b}) + 1 := by
  have h (d : Bool) := erase_two (connected_of_four_cuts hg.cuts) (even_color he hg d) a b
    (P ∪ {a,b})
  have h₁ := h true
  have h₂ := h false
  rw [openCost,pairCost,Fintype.sum_bool,Fintype.sum_bool]
  simp only [color,mem_filter,mem_univ,true_and,jump] at h₁ h₂ ⊢
  cases ha : x a <;> cases hb : x b <;> simp only [ha,hb] at h₁ h₂ ⊢ <;> simp at h₁ h₂ ⊢ <;> omega

#print axioms open_pair_cost


end
end RailBridge.FactorSwap
