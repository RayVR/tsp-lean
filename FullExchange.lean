import FixedLift.Contract

/-!
# Exchange the full common weight of two disjoint edges

Each of the two new pairs can lose slack on a different family of cuts.
Posimodularity gives enough total slack. The split keeps every denominator
that scales both the initial point and the requested amount to integers.
-/

namespace FractionalCuts
open Finset PairMeanCost
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x c : V → V → ℝ} {a b p q : V}

private theorem swap_slack (hx : SubtourFeasible x) {S T : Finset V}
    (ha : a ∈ S) (hp : p ∈ S) (hb : b ∉ S) (hq : q ∉ S)
    (ha' : a ∈ T) (hq' : q ∈ T) (hb' : b ∉ T) (hp' : p ∉ T) :
    4 + 2 * x a b ≤ cutWeight x S + cutWeight x T := by
  have hs : 2 ≤ cutWeight x (S \ T) :=
    hx.subtour _ ⟨p,mem_sdiff.mpr ⟨hp,hp'⟩⟩ fun h =>
      (mem_sdiff.mp (h.symm ▸ mem_univ a)).2 ha'
  have ht : 2 ≤ cutWeight x (T \ S) :=
    hx.subtour _ ⟨q,mem_sdiff.mpr ⟨hq',hq⟩⟩ fun h =>
      (mem_sdiff.mp (h.symm ▸ mem_univ a)).2 ha
  have hcross : x a b ≤ crossWeight x (S ∩ T) (S ∪ T)ᶜ := by
    refine (single_le_sum (s := (S ∪ T)ᶜ) (f := x a)
      (fun i _ => hx.nonneg _ _) (show b ∈ (S ∪ T)ᶜ by simp [hb,hb'])).trans ?_
    exact single_le_sum (f := fun i => ∑ j ∈ (S ∪ T)ᶜ, x i j)
      (fun _ _ => sum_nonneg fun _ _ => hx.nonneg _ _) (mem_inter.mpr ⟨ha,ha'⟩)
  rw [posimodularity hx.symm]
  linarith

omit [Fintype V] in
private theorem integral_delta (a p b q i j : V) :
    ∃ k : ℤ, twoOptDelta a p b q i j = k := by
  have h (u v : V) : ∃ k : ℤ, edgeInd u v i j = k := by
    exact ⟨(if i = u ∧ j = v then 1 else 0) + (if i = v ∧ j = u then 1 else 0),
      by simp [edgeInd, apply_ite (Int.cast : ℤ → ℝ)]⟩
  obtain ⟨e,he⟩ := h a p
  obtain ⟨f,hf⟩ := h b q
  obtain ⟨g,hg⟩ := h a b
  obtain ⟨k,hk⟩ := h p q
  exact ⟨e+f-g-k,by simp [twoOptDelta,he,hf,hg,hk]⟩

omit [Fintype V] in
private theorem scale_step {d : ℕ} {s : ℝ}
    (h : NatScaled d x) (hs : ∃ m : ℤ, (d : ℝ)*s = m)
    (hn : ∀ i j, 0 ≤ x i j + s * twoOptDelta a p b q i j) :
    NatScaled d (fun i j => x i j + s * twoOptDelta a p b q i j) := by
  apply natScaled_of_int hn
  intro i j
  obtain ⟨m,hm⟩ := hs
  obtain ⟨e,he⟩ := integral_delta a p b q i j
  obtain ⟨k,hk⟩ := h i j
  refine ⟨k + m*e,?_⟩
  simp only [mul_add,← mul_assoc,hm,he,hk,Int.cast_add,Int.cast_natCast,Int.cast_mul]

/-- Transfer t from each old edge. The first pairing gets s and the
other one gets t − s. The formula for the cost holds for every symmetric price. -/
theorem full_exchange (hx : SubtourFeasible x)
    (hab : a ≠ b) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) (hpq : p ≠ q)
    {t : ℝ} (ht : 0 ≤ t) (hta : t ≤ x a b) (htp : t ≤ x p q) :
    ∃ (s : ℝ) (z : V → V → ℝ), 0 ≤ s ∧ s ≤ t ∧ SubtourFeasible z ∧
      z a b = x a b - t ∧ z p q = x p q - t ∧
      (∀ i j, z i j = x i j + s * twoOptDelta a p b q i j +
        (t - s) * twoOptDelta a q b p i j) ∧
      (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        objective c z - objective c x =
          s * (c a p + c b q) + (t-s) * (c a q + c b p) - t * (c a b + c p q)) ∧
      ∀ d : ℕ, NatScaled d x → (∃ k : ℕ, (d : ℝ)*t = k) →
        NatScaled d z ∧ ∃ m : ℕ, (d : ℝ)*s = m := by
  obtain ⟨S,ha,hp,hb,hq,hm⟩ := minimum_twoOpt_cut hx hab haq hbp.symm hpq
  have hS := hx.subtour S ⟨a,ha⟩ (fun h => hb (h.symm ▸ mem_univ b))
  let s := min t ((cutWeight x S - 2) / 2)
  have hs : 0 ≤ s := le_min ht (by linarith)
  have hst : s ≤ t := min_le_left _ _
  have hsc (U : Finset V) (hu : Separates U a p b q) : 2 + 2*s ≤ cutWeight x U := by
    have : s ≤ (cutWeight x S - 2) / 2 := min_le_right _ _
    linarith [hm U hu]
  let y := fun i j => x i j + s * twoOptDelta a p b q i j
  have hfirst (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) :=
    twoOpt_step hc hx hap hab haq hbp.symm hpq hbq hs (hst.trans hta) (hst.trans htp) hsc
  have hy : SubtourFeasible y := (hfirst x hx.symm).1
  have hyab : y a b = x a b - s := by
    simp [y,twoOptDelta,edgeInd,hab,hap,haq,hbp,hbq,sub_eq_add_neg]
  have hypq : y p q = x p q - s := by
    simp [y,twoOptDelta,edgeInd,hap.symm,haq.symm,hbp.symm,hbq.symm,hpq,sub_eq_add_neg]
  have hsecondCut (U : Finset V) (hu : Separates U a q b p) :
      2 + 2*(t-s) ≤ cutWeight y U := by
    have hv : ¬ Separates U a p b q := by
      rcases hu with ⟨_,hu,_,_⟩ | ⟨_,_,_,hu⟩ <;> unfold Separates <;> tauto
    have hv' : cutWeight x U ≤ cutWeight y U := by
      unfold y
      rw [cutWeight_linear]
      exact le_add_of_nonneg_right (mul_nonneg hs (cutWeight_twoOptDelta_nonneg hv))
    refine le_trans ?_ hv'
    have hineq (T : Finset V) (ha' : a ∈ T) (hq' : q ∈ T) (hb' : b ∉ T) (hp' : p ∉ T) :
        2 + 2*(t-s) ≤ cutWeight x T := by
      have hc := swap_slack hx ha hp hb hq ha' hq' hb' hp'
      have hu' := hx.subtour T ⟨a,ha'⟩ (fun h => hb' (h.symm ▸ mem_univ b))
      unfold s
      rcases min_choice t ((cutWeight x S - 2)/2) with h | h <;> rw [h] <;> linarith
    rcases hu with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
    · exact hineq U h1 h2 h3 h4
    rw [← cutWeight_compl hx.symm U]
    exact hineq _ (mem_compl.mpr h3) (mem_compl.mpr h4)
      (by simp [h1]) (by simp [h2])
  let z := fun i j => y i j + (t-s) * twoOptDelta a q b p i j
  have hsecond (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) :=
    twoOpt_step hc hy haq hab hap hbq.symm hpq.symm hbp (sub_nonneg.mpr hst)
      (by rw [hyab]; linarith) (by rw [hy.symm q p,hypq]; linarith) hsecondCut
  have hz : SubtourFeasible z := (hsecond x hx.symm).1
  refine ⟨s,z,hs,hst,hz,?_,?_,fun _ _ => rfl,?_,?_⟩
  · simp [z,hyab,twoOptDelta,edgeInd,hab,hap,haq,hbp,hbq]
  · simp [z,hypq,twoOptDelta,edgeInd,hap.symm,haq.symm,hbp.symm,hbq.symm,hpq]
  · intro c hc
    have h₁ := (hfirst c hc).2
    have h₂ := (hsecond c hc).2
    rw [hc q p] at h₂
    unfold z y
    linarith
  intro d hd hdt
  have hd' : ∃ m : ℤ, (d : ℝ)*s = m := by
    obtain ⟨k,hk⟩ := hdt
    obtain ⟨_,⟨l,rfl⟩,hl⟩ := evenScaledCuts_of_feasible hx hd S
    unfold s
    rcases min_choice t ((cutWeight x S - 2)/2) with h | h <;> rw [h]
    · exact ⟨k,by simpa using hk⟩
    refine ⟨(l : ℤ)-d,?_⟩
    push_cast at hl ⊢
    linarith
  have hdy : NatScaled d y := scale_step hd hd' hy.nonneg
  obtain ⟨m,hm'⟩ := hd'
  obtain ⟨k,hk⟩ := hdt
  have hdm : (0 : ℤ) ≤ m := by
    exact_mod_cast (show (0 : ℝ) ≤ m by rw [← hm']; exact mul_nonneg (Nat.cast_nonneg _) hs)
  refine ⟨scale_step hdy ⟨(k : ℤ)-m,?_⟩ hz.nonneg,m.toNat,?_⟩
  · rw [mul_sub,hk,hm']
    simp
  rw [hm']
  exact_mod_cast (Int.toNat_of_nonneg hdm).symm

#print axioms full_exchange

/-- If both edges pass through the same point, the exchange can remove
the lighter one at no increase in price. One table works for every metric
with this property. Edges away from the four ends keep their initial weights. -/
theorem exchange_at_point (hx : SubtourFeasible x)
    (hab : a ≠ b) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) (hpq : p ≠ q)
    (h : x a b ≤ x p q) :
    ∃ z : V → V → ℝ, SubtourFeasible z ∧ z a b = 0 ∧ z p q = x p q - x a b ∧
      (∀ i j, i ≠ a → i ≠ b → i ≠ p → i ≠ q → z i j = x i j) ∧
      (∀ d, NatScaled d x → NatScaled d z) ∧
      ∀ (c : V → V → ℝ) (f : V → ℝ), (∀ i j, c i j = c j i) →
        (∀ i j, c i j ≤ f i + f j) → c a b = f a + f b → c p q = f p + f q →
          objective c z ≤ objective c x := by
  obtain ⟨s,z,hs,hst,hz,hzab,hzpq,he,hc,hd⟩ :=
    full_exchange hx hab hap haq hbp hbq hpq (hx.nonneg a b) le_rfl h
  refine ⟨z,hz,hzab.trans (sub_self _),hzpq,?_,fun d hdx => (hd d hdx (hdx a b)).1,?_⟩
  · intro i j ha hb hp hq
    simp [he,twoOptDelta,edgeInd,ha,hb,hp,hq]
  intro c f hsym hf h₁ h₂
  have hp₁ : c a p + c b q ≤ c a b + c p q := by linarith [hf a p,hf b q]
  have hp₂ : c a q + c b p ≤ c a b + c p q := by linarith [hf a q,hf b p]
  linarith [hc c hsym,mul_le_mul_of_nonneg_left hp₁ hs,
    mul_le_mul_of_nonneg_left hp₂ (sub_nonneg.mpr hst)]

/-- A unique minimum, even among points with a prescribed denominator,
precludes a common point on two disjoint support edges. -/
theorem no_common_point {d : ℕ}
    (hx : SubtourFeasible x) (hd : NatScaled d x)
    (hc : ∀ i j, c i j = c j i)
    (hmin : ∀ z, SubtourFeasible z → NatScaled d z → objective c z ≤ objective c x → z = x)
    {f : V → ℝ} (hf : ∀ i j, c i j ≤ f i + f j)
    (hab : 0 < x a b) (hpq : 0 < x p q)
    (he : c a b = f a + f b) (he' : c p q = f p + f q) :
    a = p ∨ a = q ∨ b = p ∨ b = q := by
  by_contra h
  push_neg at h
  obtain ⟨hap,haq,hbp,hbq⟩ := h
  have ha : a ≠ b := fun h => by subst b; simp [hx.diag_zero] at hab
  have hp : p ≠ q := fun h => by subst q; simp [hx.diag_zero] at hpq
  rcases le_total (x a b) (x p q) with hle | hle
  · obtain ⟨z,hz,h0,_,_,hs,hu⟩ := exchange_at_point hx ha hap haq hbp hbq hp hle
    rw [hmin z hz (hs d hd) (hu c f hc hf he he')] at h0
    exact hab.ne' h0
  obtain ⟨z,hz,h0,_,_,hs,hu⟩ :=
    exchange_at_point hx hp hap.symm hbp.symm haq.symm hbq.symm ha hle
  rw [hmin z hz (hs d hd) (hu c f hc hf he' he)] at h0
  exact hpq.ne' h0

#print axioms exchange_at_point
#print axioms no_common_point

end
end FractionalCuts
