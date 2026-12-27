import FactorSwaps.ColorPairs
import FactorSwaps.Uncross

/-!
# Three intact incidences

Each pair of edges to large parts has a set that contains their far ends.
If all memberships survive on three edges, the three sets are nested.
Two of the sets can accept the central vertex and save two exits each.
-/

namespace RailBridge.FactorSwap
open Finset
noncomputable section

variable {V E I : Type} [DecidableEq V] [DecidableEq E] [Fintype I]
    {F H : I → Finset V} {P : Finset E} {z : E → V} {k : E → Fin 4} {d : I → Duo}

private theorem three_tips {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) {S : Finset V}
    (h₁ : z a ∈ S) (h₂ : z b ∈ S) (h₃ : z c ∈ S) :
    3 ≤ (P.filter fun e => z e ∈ S).card := by
  have h : ({a,b,c} : Finset E) ⊆ P.filter fun e => z e ∈ S := by
    simp [insert_subset_iff,ha,hb,hc,h₁,h₂,h₃]
  simpa [hab,hac,hbc] using card_le_card h

private theorem two_sets {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hn : Nested H) {i j l : I} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : z a ∈ H i ∧ z b ∈ H i) (hj : z a ∈ H j ∧ z c ∈ H j)
    (hl : z b ∈ H l ∧ z c ∈ H l) :
    2 ≤ (univ.filter fun t => 3 ≤ (P.filter fun e => z e ∈ H t).card).card := by
  let T := univ.filter fun t => 3 ≤ (P.filter fun e => z e ∈ H t).card
  have h (t) (ha' : z a ∈ H t) (hb' : z b ∈ H t) (hc' : z c ∈ H t) : t ∈ T :=
    mem_filter.mpr ⟨mem_univ _,three_tips hab hac hbc ha hb hc ha' hb' hc'⟩
  have h₁ : i ∈ T ∨ j ∈ T := by
    rcases hn i j with h'|h'|h'
    · exact (disjoint_left.mp h' hi.1 hj.1).elim
    · exact .inr (h j hj.1 (h' hi.2) hj.2)
    exact .inl (h i hi.1 hi.2 (h' hj.2))
  have h₂ : i ∈ T ∨ l ∈ T := by
    rcases hn i l with h'|h'|h'
    · exact (disjoint_left.mp h' hi.2 hl.1).elim
    · exact .inr (h l (h' hi.1) hl.1 hl.2)
    exact .inl (h i hi.1 hi.2 (h' hl.2))
  have h₃ : j ∈ T ∨ l ∈ T := by
    rcases hn j l with h'|h'|h'
    · exact (disjoint_left.mp h' hj.2 hl.2).elim
    · exact .inr (h l (h' hj.1) hl.1 hl.2)
    exact .inl (h j hj.1 (h' hl.1) hj.2)
  change 2 ≤ T.card
  by_contra! ht
  have hle {a b : I} (h : a ∈ T) (h' : b ∈ T) := card_le_one_iff.mp
    (show T.card ≤ 1 by omega) h h'
  have : ¬(i ∈ T ∧ j ∈ T) := fun g => hij (hle g.1 g.2)
  have : ¬(i ∈ T ∧ l ∈ T) := fun g => hil (hle g.1 g.2)
  have : ¬(j ∈ T ∧ l ∈ T) := fun g => hjl (hle g.1 g.2)
  tauto

omit [DecidableEq E] [Fintype I] in
private theorem separate_index {i j : I} {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hi : a ∈ (d i).val ∧ b ∈ (d i).val) (hj : c ∈ (d j).val) : i ≠ j := by
  rintro rfl
  rw [duo_eq hab hi.1 hi.2] at hj
  simp [duo,hac.symm,hbc.symm] at hj

private theorem intact (hn : Nested H) (hs : ∀ i, H i ⊆ F i)
    (hk : Set.InjOn k P)
    (hp : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ∃ i, (k a ∈ (d i).val ∧ k b ∈ (d i).val) ∧
      z a ∈ F i ∧ z b ∈ F i)
    (ht : 3 ≤ (P.filter fun e => multiplicity H (z e) = multiplicity F (z e)).card) :
    2 ≤ (univ.filter fun t => 3 ≤ (P.filter fun e => z e ∈ H t).card).card := by
  let T := P.filter fun e => multiplicity H (z e) = multiplicity F (z e)
  change 3 ≤ T.card at ht
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨c,hc,hc'⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({a,b} : Finset E).card < T.card by rw [card_pair hab]; omega)
  have hac : a ≠ c := by intro h; exact hc' (by simp [h])
  have hbc : b ≠ c := by intro h; exact hc' (by simp [h])
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  obtain ⟨hc,hc'⟩ := mem_filter.mp hc
  obtain ⟨i,hi,h₁,h₂⟩ := hp a ha b hb hab
  obtain ⟨j,hj,h₃,h₄⟩ := hp a ha c hc hac
  obtain ⟨l,hl,h₅,h₆⟩ := hp b hb c hc hbc
  have ab : k a ≠ k b := fun h => hab (hk ha hb h)
  have ac : k a ≠ k c := fun h => hac (hk ha hc h)
  have bc : k b ≠ k c := fun h => hbc (hk hb hc h)
  exact two_sets hab hac hbc ha hb hc hn
    (separate_index ab ac bc hi hj.2) (separate_index ab ac bc hi hl.2)
    (separate_index ac ab bc.symm hj hl.1)
    ⟨kept_of_eq hs ha' i h₁,kept_of_eq hs hb' i h₂⟩
    ⟨kept_of_eq hs ha' j h₃,kept_of_eq hs hc' j h₄⟩
    ⟨kept_of_eq hs hb' l h₅,kept_of_eq hs hc' l h₆⟩

/-- The part charges include three units per incident edge.
This is the additional amount for an exterior vertex. -/
def extra (k : ℕ) : ℕ := 3*k - 2*(k-2)

theorem incidence_bound (hn : Nested H) (hs : ∀ i, H i ⊆ F i)
    (he : ∀ v, multiplicity H v % 2 = multiplicity F v % 2)
    (hk : Set.InjOn k P) (h4 : P.card ≤ 4)
    (hm : ∀ e ∈ P, multiplicity F (z e) = 6)
    (hp : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ∃ i, (k a ∈ (d i).val ∧ k b ∈ (d i).val) ∧
      z a ∈ F i ∧ z b ∈ F i) :
    ∑ e ∈ P, multiplicity H (z e) ≤ 3 * P.card + extra P.card +
      2 * (univ.filter fun i => 3 ≤ (P.filter fun e => z e ∈ H i).card).card := by
  let T := P.filter fun e => multiplicity H (z e) = multiplicity F (z e)
  have hc : ∑ e ∈ P, multiplicity H (z e) ≤ 4 * P.card + 2 * T.card := by
    have h (e) (h : e ∈ P) : multiplicity H (z e) ≤ 4 +
        2 * (if multiplicity H (z e) = multiplicity F (z e) then 1 else 0) := by
      have := he (z e)
      have := multiplicity_le hs (z e)
      have := hm e h
      split <;> omega
    have hsum := sum_le_sum h
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hsum
    unfold T
    rw [card_filter,mul_comm 4]
    exact hsum
  have hsub : T.card ≤ P.card := card_le_card (filter_subset _ _)
  unfold extra
  by_cases ht : 3 ≤ T.card
  · have := intact hn hs hk hp ht
    omega
  omega

#print axioms incidence_bound

end
end RailBridge.FactorSwap
