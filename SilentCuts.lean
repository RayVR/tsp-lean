import CutSignals

/-!
# From a projected demand to a tour

A shore with no crossing step has total demand zero.
A second capacity table pays for a forest only at such shores.
Two copies of its edges preserve parity.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts TSPRealTours CutObjectives
variable {V I E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → V × V} {c x : V → V → ℝ} {d : V → I → 𝔽}

private theorem silent {t : E → I → 𝔽}
    (hb : ∀ i : Option I, ∀ f : V → 𝔽,
      (∑ e, (f (g e).1 + f (g e).2) * i.elim 1 (t e)) = ∑ v, f v * i.elim 0 (d v))
    (S : Finset V) (hS : ∀ e, (g e).1 ∈ S ↔ (g e).2 ∈ S) :
    ∑ v ∈ S, d v = 0 := by
  let f (v : V) : 𝔽 := if v ∈ S then 1 else 0
  have hf (e : E) : f (g e).1 = f (g e).2 := by simp only [f,hS e]
  funext i
  have he := hb (some i) f
  simp only [hf,CharTwo.add_self_eq_zero,zero_mul,sum_const_zero] at he
  simpa [f,ite_mul,← sum_filter,sum_apply] using he.symm

variable [Nontrivial V]

private theorem double_forest (r : V)
    (he : ∀ f : V → 𝔽, ∑ e, (f (g e).1 + f (g e).2) = 0)
    (F : Finset (V × V))
    (hc : ∀ f : V → Bool, (∀ e, f (g e).1 = f (g e).2) →
      (∀ p ∈ F, f p.1 = f p.2) → ∀ u v, f u = f v)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (∑ e, c (g e).1 (g e).2) + 2 * ∑ p ∈ F, c p.1 p.2 := by
  classical
  let a : E ⊕ (↥F × Bool) → V × V := Sum.elim g fun p => p.1.val
  have hp (f : V → 𝔽) : (∑ e, (f (a e).1 + f (a e).2)) = 0 := by
    simp only [a,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
      he,Fintype.sum_bool,CharTwo.add_self_eq_zero,sum_const_zero]
  have hj (f : V → Bool) (hf : ∀ e, f (a e).1 = f (a e).2) :=
    hc f (fun e => hf (.inl e)) (fun p h => hf (.inr (⟨p,h⟩,false)))
  obtain ⟨l,hl,hcost⟩ := parity_tour r a hp hj
  refine ⟨l,hl,(hcost c hs hz ht).trans_eq ?_⟩
  simp only [a,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_bool,← two_mul,← mul_sum,sum_coe_sort F (fun p => c p.1 p.2)]

/-- A cut bound on zero sums suffices. Other cuts put no condition on the capacity x. -/
theorem silent_cut_tour [Fintype I] (r : V)
    (hd : ∑ v, d v = 0) {b : ℝ} (hb : 0 < b)
    (hx : ∀ i j, 0 ≤ x i j)
    (hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      (∑ v ∈ S, d v) = 0 → b ≤ cutWeight x S)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ L : AddGroupSeminorm (Option I × V → 𝔽), Short c L (block I) ∧
      ∃ l, IsTour r l ∧ pathCost c r l r ≤
        L (∑ v, (block I v).linear (d v)) + 4 / b * objective c x := by
  classical
  obtain ⟨L,hL,hrep⟩ := block_length r hn I
  obtain ⟨E,hE,g,t,hg,hval⟩ := hrep d hd
  let y (i j : V) : ℝ := if ∃ e, g e = (i,j) then 1 else 0
  let z (i j : V) := 12 / b * x i j
  have hzn (i j : V) : 0 ≤ z i j := mul_nonneg (by positivity) (hx i j)
  have hy (e : E) : y (g e).1 (g e).2 = 1 := if_pos ⟨e,rfl⟩
  have hmin (S : Finset V) (hS : S.Nonempty) (hC : Sᶜ.Nonempty)
      (h : ∀ i j, y i j = 1 → (i ∈ S ↔ j ∈ S)) :
      12 ≤ cutWeight z S + ∑ _i ∈ S, (0:ℝ) := by
    have h0 := silent hg S (fun e => h _ _ (hy e))
    have he : cutWeight z S = (12 / b) * cutWeight x S := by
      unfold cutWeight crossWeight z
      simp only [← mul_sum]
    rw [sum_const_zero,add_zero,he]
    exact (div_mul_cancel₀ (12:ℝ) hb.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hcut S hS hC h0) (by positivity))
  obtain ⟨F,_,hc,hp⟩ := PricedForest.priced_forest_deficit_general
    (y := y) hzn (fun _ => 0) (by simp) hmin hn
  have hj (f : V → Bool) (hf : ∀ e, f (g e).1 = f (g e).2)
      (hF : ∀ p ∈ F, f p.1 = f p.2) : ∀ u v, f u = f v := by
    apply hc f
    intro p h
    rcases mem_union.mp h with h|h
    · have he : ∃ e, g e = p := by simpa [y] using (mem_filter.mp h).2
      obtain ⟨e,rfl⟩ := he
      exact hf e
    exact hF p h
  have he (f : V → 𝔽) : ∑ e, (f (g e).1 + f (g e).2) = 0 := by
    simpa using hg none f
  obtain ⟨l,hl,hcost⟩ := double_forest r he F hj hs hz ht
  refine ⟨L,hL,l,hl,hcost.trans ?_⟩
  rw [hval]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [objective_comm,objective_mul c x,objective_comm x c]
  ring

#print axioms silent_cut_tour

/-- The labels depend on the subtour point. They work for all costs on the original cities. -/
theorem projected_tour (r : V) (hx : SubtourFeasible x) {h : ℕ} (hh : 0 < h)
    (I : Type) [Fintype I] (hi : Fintype.card V ^ h ≤ 2 ^ Fintype.card I) :
    ∃ d : V → I → 𝔽, (∑ v, d v) = 0 ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ L : AddGroupSeminorm (Option I × V → 𝔽), Short c L (block I) ∧
          ∃ l, IsTour r l ∧ pathCost c r l r ≤
            L (∑ v, (block I v).linear (d v)) + 4 / h * objective c x := by
  obtain ⟨d,hd,hs⟩ := light_cut_labels r hx h I hi
  refine ⟨d,hd,fun _ => silent_cut_tour r hd (by exact_mod_cast hh : (0:ℝ) < h) hx.nonneg ?_⟩
  exact fun S ha hb he => le_of_not_ge fun hw => hs S ha hb hw he

#print axioms projected_tour

end
end RailBridge.Transport
