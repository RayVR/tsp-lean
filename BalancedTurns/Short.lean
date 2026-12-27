import BalancedTurns.Few

/-!
# Turn counts at the one possible isolated vertex

A turn on two surviving edges pays for the only possible lost
connection. When the colors differ, no repair is necessary.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

variable {J : Type} [Fintype J] {x : J → E → Bool} {m : ℕ} {T P : Finset E}

omit [Fintype V] [DecidableEq V] in
private theorem short_row (hc : Connected g univ)
    (ha : a ∉ T) (hb : b ∉ T)
    (h₁ : Connected g (insert a (P ∪ T)ᶜ)) (h₂ : Connected g (insert b (P ∪ T)ᶜ))
    (y : E → Bool) :
    openCost g y T P + jump (y a) (y b) ≤ 1 := by
  have h (d : Bool) : repairRank g (color y d \ T) (P ∪ T) ≤
      if y a = d ∨ y b = d then 0 else 1 := by
    split
    next hh =>
      apply Nat.le_zero.mpr
      rw [repairRank_eq_zero_iff hc]
      rcases hh with h|h
      · exact connected_mono h₁ (insert_subset (by simp [color,h,ha]) subset_union_right)
      exact connected_mono h₂ (insert_subset (by simp [color,h,hb]) subset_union_right)
    have hj := connected_mono h₁ (subset_union_right (s₁ := color y d \ T))
    apply (repair_rank_le hc hj _).trans
    have hs : (insert a (P ∪ T)ᶜ ∩ (P ∪ T)) ⊆ {a} := by
      intro e he
      simp only [mem_inter,mem_insert,mem_compl] at he
      exact mem_singleton.mpr (he.1.resolve_right (not_not.mpr he.2))
    simpa using card_le_card hs
  have hl := h true
  have hr := h false
  rw [openCost,Fintype.sum_bool]
  cases ha' : y a <;> cases hb' : y b <;> simp [ha',hb',jump] at hl hr ⊢ <;> omega

theorem TurnList.short_open (ht : TurnList g X m x) (hg : Quartic g)
    (hn : 4 ≤ Fintype.card V) (hw : Ten.CutBound g)
    (hs : ∀ v, 3 ≤ (star g v \ T).card) (hp : (P ∪ T).card ≤ 5) :
    ∑ j, openCost g (x j) T P ≤ 199*m*P.card := by
  have hc := connected_of_four_cuts hg.cuts
  by_cases hd : Connected g (P ∪ T)ᶜ
  · have h (j) (d : Bool) : repairRank g (color (x j) d \ T) (P ∪ T) = 0 :=
      (repairRank_eq_zero_iff hc _ _).mpr (connected_mono hd subset_union_right)
    simp [openCost,h]
  obtain ⟨v,hv,he⟩ := five_removed hn hw hp hd
  have hsub : star g v \ T ⊆ P := by
    intro e hh
    exact (mem_union.mp (hv (mem_sdiff.mp hh).1)).resolve_right (mem_sdiff.mp hh).2
  have hh := (hs v).trans (card_le_card hsub)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) (hs v))
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
  obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hb
  have hr := sum_le_sum (s := univ) fun j _ => short_row hc h₂ h₄ (he a h₁) (he b h₃) (x j)
  rw [sum_add_distrib,ht.counts v a h₁ b h₃ hab,sum_const,card_univ,ht.size,smul_eq_mul,mul_one] at hr
  have h₀ := Nat.mul_le_mul_right m (show 680 ≤ 680 +
    120 * jump (decide (a ∈ X)) (decide (b ∈ X)) by omega)
  exact le_trans (show _ ≤ 199*m*3 by omega) (Nat.mul_le_mul_left _ hh)

#print axioms TurnList.short_open


end
end RailBridge.FactorSwap
