import ManyPairs.Weights

/-!
# Half-integral points with higher prices on unit edges

The prices on the support can be zero or b. An edge of weight one also permits
any price above b. The metric on the other pairs is unrestricted.
-/

namespace RailBridge.Paired
open Finset FractionalCuts TSPRealTours
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x c z : V → V → ℝ}

omit [Fintype V] [DecidableEq E] in
private theorem positive_copy (hl : ∀ e, (g e).1 ≠ (g e).2) (e : E) :
    0 < graphPoint 4 g (g e).1 (g e).2 := by
  unfold graphPoint
  apply mul_pos (by norm_num)
  exact sum_pos' (fun _ _ => edgeInd_nonneg _ _ _ _)
    ⟨e,mem_univ _,by simp [edgeInd,hl e]⟩

omit [Fintype V] [DecidableEq E] in
private theorem parallel_copy (hl : ∀ e, (g e).1 ≠ (g e).2) {e : E}
    (hx : graphPoint 4 g (g e).1 (g e).2 ≠ 1/2) :
    ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap) := by
  refine Classical.byContradiction fun hn => hx ?_
  unfold graphPoint
  rw [sum_eq_single e]
  · norm_num [edgeInd,hl e]
  · intro d _ hde
    have h₁ : ¬ ((g e).1 = (g d).1 ∧ (g e).2 = (g d).2) :=
      fun h => hn ⟨d,hde,Or.inl (Prod.ext h.1.symm h.2.symm)⟩
    have h₂ : ¬ ((g e).1 = (g d).2 ∧ (g e).2 = (g d).1) :=
      fun h => hn ⟨d,hde,Or.inr (Prod.ext h.2.symm h.1.symm)⟩
    rw [edgeInd,if_neg h₁,if_neg h₂,add_zero]
  simp

omit [Fintype V] [DecidableEq E] in
private theorem priced_copy {b : ℝ} (cs : ∀ i j, c i j = c j i)
    (h : ∃ i j, 0 < graphPoint 4 g i j ∧ b ≤ c i j) :
    ∃ e, b ≤ c (g e).1 (g e).2 := by
  obtain ⟨i,j,hx,hij⟩ := h
  refine Classical.byContradiction fun hn => hx.ne' ?_
  unfold graphPoint
  rw [sum_eq_zero,mul_zero]
  intro e _
  have h₁ : ¬ (i = (g e).1 ∧ j = (g e).2) :=
    fun h => hn ⟨e,by rw [← h.1,← h.2]; exact hij⟩
  have h₂ : ¬ (i = (g e).2 ∧ j = (g e).1) :=
    fun h => hn ⟨e,by rw [← h.1,← h.2,cs]; exact hij⟩
  rw [edgeInd,if_neg h₁,if_neg h₂,add_zero]

/-- The symmetric table z pays for variation in support prices.
Its objective cost at most b suffices if some support edge costs at least b. -/
theorem half_price_bound [Nontrivial V] (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (zs : ∀ i j, z i j = z j i) (hz : ∀ i j, 0 ≤ z i j)
    {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 2*b)
    (hr : t = 0 ∨ ∃ i j, 0 < x i j ∧ b ≤ c i j)
    (hp : ∀ i j, 0 < x i j → 4 * c i j ≤ z i j ∨
      (b ≤ c i j + z i j ∧ (2 * c i j ≤ 2*b + z i j ∨ x i j ≠ 1/2))) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o + t ≤ 4 * objective c x + 2 * objective z x := by
  classical
  obtain ⟨E,_,g,hg,hl,rfl⟩ := half_quartic hx hh
  let w (e) := c (g e).1 (g e).2
  let p (e) := z (g e).1 (g e).2
  have hw (e) : 0 ≤ w e := by
    have := ct (g e).1 (g e).2 (g e).1
    rw [cz,cs (g e).2 (g e).1] at this
    unfold w
    linarith
  have hprice (e) : 4 * w e ≤ p e ∨ (b ≤ w e + p e ∧
      (2 * w e ≤ 2*b + p e ∨ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap))) := by
    rcases hp _ _ (positive_copy hl e) with he|⟨he,hk⟩
    · exact Or.inl he
    exact Or.inr ⟨he,hk.imp_right (parallel_copy hl)⟩
  obtain ⟨X,F,he,hc,hcost⟩ := four_price_walk hg.cuts w p hb hw (fun _ => hz _ _)
    ht (hr.imp_right (priced_copy cs)) hprice
  obtain ⟨l,htour,hle⟩ := parity_completion_tour o he hc
  refine ⟨l,htour,?_⟩
  rw [graphPoint_cost _ _ _ cs,graphPoint_cost _ _ _ zs]
  push_cast
  unfold w p at hcost
  linarith only [hle c cs cz ct,hcost]

#print axioms half_price_bound

/-- Each positive entry of x can have price zero or b.
An entry equal to one also permits an arbitrary price above b.
If any support edge has positive price, the tour saves at least 2b/3. -/
theorem half_parallel_tour [Nontrivial V] (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ i j, 0 < x i j → c i j = 0 ∨ c i j = b ∨ (x i j = 1 ∧ b ≤ c i j)) :
    ∃ l, IsTour o l ∧ pathCost c o l o ≤ 4/3 * objective c x ∧
      ((∃ i j, 0 < x i j ∧ 0 < c i j) → 3 * pathCost c o l o + 2*b ≤ 4 * objective c x) := by
  classical
  let t := if ∃ i j, 0 < x i j ∧ 0 < c i j then 2*b else 0
  have ht : 0 ≤ t ∧ t ≤ 2*b := by unfold t; split <;> constructor <;> linarith
  have hr : t = 0 ∨ ∃ i j, 0 < x i j ∧ b ≤ c i j := by
    unfold t
    split
    · next h =>
      obtain ⟨i,j,hij,hi⟩ := h
      refine Or.inr ⟨i,j,hij,?_⟩
      rcases hp i j hij with h|h|h
      · exact (hi.ne' h).elim
      · exact h.ge
      exact h.2
    exact Or.inl rfl
  have hprice (i j) (hij : 0 < x i j) :
      4 * c i j ≤ 0 ∨ (b ≤ c i j + 0 ∧ (2*c i j ≤ 2*b + 0 ∨ x i j ≠ 1/2)) := by
    rcases hp i j hij with h|h|⟨h,hc⟩
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr (by simp [h])
    exact Or.inr ⟨by simpa using hc,Or.inr (by rw [h]; norm_num)⟩
  obtain ⟨l,hl,h⟩ := half_price_bound hx hh o cs cz ct (z := fun _ _ => 0)
    (fun _ _ => rfl) (fun _ _ => le_rfl) hb ht.2 hr hprice
  have hz : objective (fun _ _ => 0) x = 0 := by simp [objective]
  rw [hz,mul_zero,add_zero] at h
  refine ⟨l,hl,by linarith only [ht.1,h],fun hn => ?_⟩
  rwa [show t = 2*b from if_pos hn] at h

#print axioms half_parallel_tour


/-- One tour works for all endpoint price bounds on this half-integral support. -/
theorem price_shift_tour [Nontrivial V] (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ k : ℕ, 2 * x i j = (k : ℝ)) (r : V) :
    ∃ l, IsTour r l ∧ ∀ (c : V → V → ℝ), (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) → ∀ (p : V → ℝ) (b : ℝ), 0 ≤ b →
      (∀ i, p i ≤ b) → (∀ i j, 0 < x i j → c i j ≤ p i + p j) →
      3 * pathCost c r l r + 4 * b ≤ 6 * (∑ i, p i) + 2 * Fintype.card V * b := by
  obtain ⟨E,_,g,hl,hd,hc,rfl⟩ := TwoPort.half_graph hx hh
  obtain ⟨X,F,he,hconn,hlen⟩ := mincut_four_length g hl hc
  obtain ⟨l,ht,hwalk⟩ := parity_completion_tour r he hconn
  refine ⟨l,ht,?_⟩
  intro c cs cz ct p b hb hp hprice
  let s (i : V) := b - p i
  let d (i j : V) := if i = j then 0 else s i + s j
  have hs (i : V) : 0 ≤ s i := sub_nonneg.mpr (hp i)
  have ds (i j : V) : d i j = d j i := by simp only [d,eq_comm,add_comm]
  have dz (i : V) : d i i = 0 := by simp [d]
  have dt (i j k : V) : d i k ≤ d i j + d j k := by
    by_cases h : i = j
    · subst j
      rw [dz,zero_add]
    by_cases h' : j = k
    · subst k
      rw [dz,add_zero]
    simp only [d,if_neg h,if_neg h']
    split <;> linarith only [hs i,hs j,hs k]
  obtain ⟨u,hu⟩ := exists_ne r
  have hsav := hwalk d ds dz dt
  rw [tourCost_of_potential d s (fun _ _ h => if_neg h) r u hu.symm l ht] at hsav
  have cap (P : Finset E) :
      (∑ e ∈ P, c (g e).1 (g e).2) + (∑ e ∈ P, d (g e).1 (g e).2) ≤ P.card * (2 * b) := by
    rw [← sum_add_distrib,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro e _
    rw [show d (g e).1 (g e).2 = _ from if_neg (hl e)]
    unfold s
    linarith only [hprice _ _ (positive_copy hl e)]
  have hn := hd (fun _ => 1)
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hn
  have hl' : 3 * ((X.card : ℝ) + 2 * F.card) + 2 ≤ 4 * Fintype.card V := by
    exact_mod_cast (show 3 * (X.card + 2 * F.card) + 2 ≤ 4 * Fintype.card V by omega)
  simp only [s,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hsav
  linarith only [hwalk c cs cz ct,hsav,cap X,cap F,mul_le_mul_of_nonneg_right hl' hb]

#print axioms price_shift_tour

end
end RailBridge.Paired
