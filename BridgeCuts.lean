import BridgeSites

/-!
# Every essential bridge must change its two end steps

A tip that has two edges from the same preceding port can take the color
of that port. Thus a tour must join the labels by single uses or by
opposite shortcuts. A direct edge and a shortcut into one tip do not suffice.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset CircuitSwitch TSPRealTours CutObjectives

variable {I : Type} {R : Equiv.Perm (I × Bool)} {n : ℕ} (d : CapRow R)

private theorem lift_cut (g : I → Bool)
    (hg : ∀ p, d.x p + d.y p = 1 → g p.1 = g (R p).1) (n : ℕ) :
    ∃ f : City I (n+2) → Bool,
      (∀ p, f (inner n p) = g p.1) ∧
      (∀ p, d.y p = 0 → f (tip _ p) = g p.1) ∧
      (∀ i, d.price (cutCost f) i = 0) ∧
      (∀ i, d.merges i → shift R (cutCost f) i 0 = 0) := by
  let a (p : I × Bool) := if d.x (R.symm p) + d.y (R.symm p) = 2 then
    g (R.symm p).1 else g p.1
  let f (v : City I (n+2)) := if v.2 = 0 then a (v.1,false) else
    if v.2 = Fin.last (n+2) then a (v.1,true) else g v.1
  have ht (p) : f (tip _ p) = a p := by
    obtain ⟨i,b⟩ := p
    cases b <;> simp [f,tip]
  have hi (p) : f (inner n p) = g p.1 := by
    obtain ⟨i,b⟩ := p
    cases b <;> simp [f,inner]
    intro h
    have ht := congrArg Fin.val h
    simp at ht
  have he (p) (h : d.y p = 0 ∨ d.x p = 1 ∨ d.u p.1 = 0) : f (tip _ p) = g p.1 := by
    have := d.balance p
    have := d.unit p.1
    have := d.short p
    rw [ht,show a p = g p.1 from if_neg (by omega)]
  have ha (p) (h : 0 < d.x p + d.y p) : f (tip _ (R p)) = g p.1 := by
    rw [ht]
    simp only [a,Equiv.symm_apply_apply]
    split
    · rfl
    have := d.direct p
    have := d.short p
    exact (hg p (by omega)).symm
  have hc (i) (hu : d.u i = 0) (t) : f (i,t) = g i := by
    by_cases h : t = 0
    · subst t
      exact he (i,false) (.inr (.inr hu))
    by_cases hl : t = Fin.last (n+2)
    · subst t
      exact he (i,true) (.inr (.inr hu))
    simp [f,h,hl]
  have hstep (i) : steps (cutCost f) i = ∑ b : Bool, cutCost f (tip _ (i,b)) (inner n (i,b)) := by
    have hm (t : Fin n) : cutCost f (i,t.succ.castSucc.castSucc) (i,t.succ.castSucc.succ) = 0 := by
      apply cutCost_eq.mpr
      simp [f]
    rw [steps,Fin.sum_univ_castSucc,Fin.sum_univ_succ,Fintype.sum_bool]
    simp only [hm,sum_const_zero,add_zero]
    rw [add_comm]
    exact congrArg₂ (· + ·) (cutCost_symm f _ _) rfl
  refine ⟨f,hi,fun p h => he p (.inl h),fun i => ?_,fun i hm => ?_⟩
  · have hh : (1 - (d.u i : ℝ)) * skips (cutCost f) i = 0 := by
      by_cases hu : d.u i = 0
      · simp [skips,cutCost,hc i hu]
      rw [show d.u i = 1 by have := d.unit i; omega]
      norm_num
    rw [d.price_eq _ (cutCost_symm f),hstep,hh,add_zero,mul_sum,← sum_add_distrib]
    refine sum_eq_zero fun b _ => ?_
    let p := (i,b)
    have hx : (d.x p : ℝ) * cutCost f (tip _ p) (tip _ (R p)) = 0 := by
      by_cases h : d.x p = 1
      · rw [cutCost_eq.mpr ((he p (.inr (.inl h))).trans (ha p (by omega)).symm),mul_zero]
      simp [show d.x p = 0 by have := d.direct p; omega]
    have hy : (d.y p : ℝ) * cutCost f (inner n p) (tip _ (R p)) = 0 := by
      by_cases h : d.y p = 0
      · simp [h]
      rw [cutCost_eq.mpr ((hi p).trans (ha p (by omega)).symm),mul_zero]
    have hz : (1 - (d.y p : ℝ)) * cutCost f (tip _ p) (inner n p) = 0 := by
      by_cases h : d.y p = 0
      · rw [cutCost_eq.mpr ((he p (.inl h)).trans (hi p).symm),mul_zero]
      rw [show d.y p = 1 by have := d.short p; omega]
      norm_num
    dsimp [p] at hx hy hz
    rw [hx,hy]
    linarith
  have h0 : f (word R n i 0) = g i := ha (i,false) (by rw [hm.2.2.1]; omega)
  have heq (t : ℕ) (h : t < 3) : f (word R n i (t+1)) = g i := by
    rw [word,dif_pos (by omega)]
    apply hc i hm.1
  simp [shift,leg,jump,cutCost,h0,heq 0 (by decide),heq 1 (by decide),heq 2 (by decide)]

private theorem tour_flat {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {r : V} {l : List V} (hl : IsTour r l) (f : V → Bool)
    (hz : pathCost (cutCost f) r l r = 0) (u v : V) : f u = f v := by
  by_contra h
  let S := univ.filter fun a => f a = f u
  have hs : S.Nonempty := ⟨u,by simp [S]⟩
  have ht : S ≠ univ := fun he => h ((mem_filter.mp (he.symm ▸ mem_univ v : v ∈ S)).2).symm
  have he : cutCost f = delta S := by
    funext a b
    simp only [cutCost,delta,S,mem_filter,mem_univ,true_and]
    cases f u <;> cases f a <;> cases f b <;> simp
  obtain ⟨x,hx,_,ho⟩ := tour_point hl
  rw [he,← ho _ (delta_symm _),objective_delta hx.symm] at hz
  linarith [hx.subtour _ hs ht]

variable [Fintype I] [DecidableEq I]

/-- Every tour of the stated price connects the labels by the single uses
and the selected bridge exchanges. -/
theorem single_or_bridge {T : Finset (I × Bool)} (ht : ∀ p ∈ ends R T, d.y p = 0)
    {F : Finset I} (hf : ∀ i ∈ F, d.merges i) {r : City I (n+2)} {l : List (City I (n+2))}
    (hl : IsTour r l) (hc : ∀ c, (∀ u v, c u v = c v u) →
      pathCost c r l r = (∑ i, d.price c i) -
        (∑ i, if i ∈ F then shift R c i 0 else 0) + ∑ p ∈ T, pairDelta (bridgeSite R n p) c)
    (g : I → Bool) (hg : ∀ p, d.x p + d.y p = 1 → g p.1 = g (R p).1)
    (hb : ∀ p ∈ T, g p.1 = g (R p).1) : ∀ i j, g i = g j := by
  haveI : Nontrivial (City I (n+2)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have := rail_card r (by omega); omega)
  obtain ⟨f,hi,he,hz,hm⟩ := d.lift_cut g hg n
  have hshift (i) : (if i ∈ F then shift R (cutCost f) i 0 else 0) = 0 := by
    split
    next h => exact hm i (hf i h)
    rfl
  have hpair (p) (h : p ∈ T) : pairDelta (bridgeSite R n p) (cutCost f) = 0 := by
    have h₁ := he p (ht _ (by simp [h]))
    have h₂ := he (R p) (ht _ (by simp [h]))
    rw [bridge_delta p _ (cutCost_symm _)]
    simp [cutCost,hi,h₁,h₂,hb p h]
  have hcost := hc _ (cutCost_symm f)
  simp only [hz,hshift,sum_eq_zero hpair,sum_const_zero,sub_zero,add_zero] at hcost
  intro i j
  rw [← show f (inner n (i,false)) = g i from hi _,← show f (inner n (j,false)) = g j from hi _]
  exact tour_flat hl f hcost _ _

#print axioms single_or_bridge

end RailBridge.Subdivision.Triangles.CapRow
