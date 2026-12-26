import RepairArea
import RepairHeights

/-!
# One chain of tests for each price

Consider the minimum cost to remove all obstructions from a state.
Its strict upper levels form a chain. A certificate on this chain
bounds the mean repair cost for any initial law.
-/

namespace RailBridge.Height
open Finset
noncomputable section

open Classical
variable {Ω E : Type} [Fintype E]
    {C : E → Set Ω} {w : E → ℝ}

private theorem minimum (hc : ∀ x, ∃ e, x ∈ C e) (w : E → ℝ) (U : Set Ω) :
    ∃ F : Finset E, Covers C U F ∧
      ∀ R : Finset E, Covers C U R → (∑ e ∈ F, w e) ≤ ∑ e ∈ R, w e := by
  have h : Covers C U univ := fun x _ => by simpa using hc x
  obtain ⟨F,hF,hl⟩ := exists_min_image (univ.filter (Covers C U))
    (fun R => ∑ e ∈ R, w e) ⟨univ,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨F,(mem_filter.mp hF).2,fun R hR => hl R (mem_filter.mpr ⟨mem_univ _,hR⟩)⟩

private def level (f : Set Ω → ℝ) (t : ℝ) : Set (Set Ω) := {U | t < f U}

omit [Fintype E] in
private theorem lower {f : Set Ω → ℝ} {t u : ℝ} (h : t ≤ u) :
    level f u ⊆ level f t := fun _ ha => lt_of_le_of_lt h ha

omit [Fintype E] in
private theorem nested (f : Set Ω → ℝ) : IsChain (· ⊆ ·) (Set.range (level f)) := by
  rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ _
  exact (le_total u t).imp lower lower

/-- The chain depends on the prices alone. Choose the law and the budgets afterwards. -/
theorem chain_for_price (hc : ∀ x, ∃ e, x ∈ C e) (hw : ∀ e, 0 ≤ w e) :
    ∃ Γ : Set (Set (Set Ω)), IsChain (· ⊆ ·) Γ ∧
      ∀ {I : Type} [Fintype I] (S : I → Set Ω) (p : I → ℝ) (b : E → ℝ),
        (∀ i, 0 ≤ p i) → Certificate C S p b Γ →
        ∃ F : I → Finset E, (∀ i, Covers C (S i) (F i)) ∧
          (∑ i, p i * ∑ e ∈ F i, w e) ≤ ∑ e, b e * w e := by
  choose F hF hmin using minimum hc w
  let f (U : Set Ω) := ∑ e ∈ F U, w e
  have hm : Monotone f := by
    intro U T h
    exact hmin U (F T) (fun x hx => hF T x (h hx))
  have hz : f ∅ ≤ 0 := by
    simpa using hmin ∅ ∅ (fun _ hx => False.elim hx)
  have hcost (U : Set Ω) : 0 ≤ f U ∧ f U ≤ ∑ e, w e :=
    ⟨sum_nonneg fun e _ => hw e,
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hw e⟩
  have hstep (U : Set Ω) (e : E) : f U ≤ w e + f (U \ C e) := by
    refine le_trans (hmin U (insert e (F (U \ C e))) ?_) ?_
    · intro x hx
      by_cases h : x ∈ C e
      · exact ⟨e,mem_insert_self _ _,h⟩
      obtain ⟨k,hk,hx'⟩ := hF (U \ C e) x ⟨hx,h⟩
      exact ⟨k,mem_insert_of_mem hk,hx'⟩
    by_cases he : e ∈ F (U \ C e)
    · rw [insert_eq_of_mem he]
      exact le_add_of_nonneg_left (hw e)
    · exact (sum_insert he).le
  refine ⟨Set.range (level f),nested f,?_⟩
  intro I _ S p b hp h
  obtain ⟨H,hH,hb,hd⟩ := h
  refine ⟨fun i => F (S i),fun i => hF (S i),?_⟩
  apply price (a := fun i => f (S i)) (f := fun e t => H e (level f t)) hp
    (sum_nonneg fun e _ => hw e) (fun i => hcost (S i))
    (fun e _ _ h => hH e (lower h)) (fun e t => hb e (level f t)) hw
  intro t ht
  have hup : IsUpperSet (level f t) := fun _ _ h hu => lt_of_lt_of_le hu (hm h)
  have hn : (∅ : Set Ω) ∉ level f t := fun h => (not_lt.mpr (hz.trans ht.le)) h
  apply le_trans (hd _ ⟨t,rfl⟩ hup hn)
  refine sum_le_sum fun e _ => sub_le_sub_left (hH e ?_) _
  intro U hU
  change t < f (U \ C e)
  change t + w e < f U at hU
  linarith only [hU,hstep U e]

#print axioms chain_for_price

end
end RailBridge.Height
