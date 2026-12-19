import GapParity
import GapAttach
import RailNecessaryCut

/-!
# The prices at the two ends of a gap

The fee for an unused gap is the cheaper side at its middle port.
The price minus this fee controls the cheaper side at each active end.
-/

namespace CircuitSwitch.Gaps

open Finset

variable {I E : Type} [DecidableEq E] {C : Equiv.Perm (E × Bool)}
    {M : Finset E} {r : I × Fin 4 → E × Bool}

private theorem ends (h : Gaps C M r) (w : E × Bool → ℝ) (i : I) (k : Fin 4) :
    tip C w (r (i,k)) ≤ cost C M r w (i,k) - fee C M r w (i,k) ∧
    tip C w (r (i,k+1)) ≤ cost C M r w (i,k) - fee C M r w (i,k) := by
  have hn := h.next i k
  unfold cost fee tip
  by_cases hm : (C (r (i,k))).1 ∈ M
  · simp only [hm,if_true] at hn ⊢
    rw [← hn,C.symm_apply_apply,C.symm_apply_apply]
    exact ⟨(min_le_right _ _).trans (by linarith only [min_le_right (w (r (i,k))) (w (C (r (i,k))))]),
      (min_le_left _ _).trans (by linarith only [min_le_left (w (r (i,k))) (w (C (r (i,k))))])⟩
  simp only [hm,if_false,add_zero,sub_zero] at hn ⊢
  rw [← hn,C.symm_apply_apply]
  exact ⟨min_le_right _ _, min_le_left _ _⟩

variable [Fintype I] [Fintype E]

/-- Each marked port pays for its share of the attachment. -/
theorem bound (h : Gaps C M r) (w : E × Bool → ℝ) :
    6 * (∑ i, charge (price C M r w i false) (price C M r w i true)) ≤
      4 * (∑ z, w z) + 3 * (∑ e ∈ M, (tip C w (e,false) + tip C w (e,true))) -
        ∑ e, (tip C w (e,false) + tip C w (e,true)) := by
  have ht (i) : 6 * charge (price C M r w i false) (price C M r w i true) ≤
      4 * (∑ k, cost C M r w (i,k)) + 2 * (∑ k, fee C M r w (i,k)) -
        ∑ k, tip C w (r (i,k)) := by
    rw [show ∀ x y : ℝ, charge x y = charge y x by
        intro x y
        rw [charge,charge,min_comm,abs_sub_comm]]
    exact gap_charge _ _ _ (fun k => (h.ends w i k).1) (fun k => (h.ends w i k).2)
  have hs := sum_le_sum (s := univ) (fun i _ => ht i)
  have he : (∑ i, ∑ k, fee C M r w (i,k)) =
      ∑ e ∈ M, (tip C w (e,false) + tip C w (e,true)) := h.sum_marked (tip C w)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,h.sum_cost w,he,
    h.sum_active (tip C w)] at hs
  rw [← sum_add_sum_compl M (fun e => tip C w (e,false) + tip C w (e,true))]
  linarith only [hs]

#print axioms bound

end CircuitSwitch.Gaps

/-!
## A circuit on the active rails

Give a marked rail the price of two copies of its path and one fee at each end.
The selection of the marked rails needs only these scalar prices.
-/

namespace CircuitSwitch.Gaps

open Finset RailBridge RailMixture TSPRealTours

variable {I E : Type} [Fintype I] [Nonempty I] [Fintype E] [DecidableEq E]
    {C : Equiv.Perm (E × Bool)} {M : Finset E} {r : I × Fin 4 → E × Bool}

theorem switches (h : Gaps C M r) (hp : Protected (rail r))
    (w : E × Bool → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ d F, Connected (tags C) (sides C M r d ∪ F) ∧
      6 * ((∑ z ∈ sides C M r d, w z) + 2 * ∑ z ∈ F, w z) ≤
        4 * (∑ z, w z) + 3 * (∑ e ∈ M, (tip C w (e,false) + tip C w (e,true))) -
          ∑ e, (tip C w (e,false) + tip C w (e,true)) := by
  obtain ⟨d,hd,hc⟩ := hp.connect h.parity (price C M r w)
  obtain ⟨F,hF,hp⟩ := h.attach hd w hw
  refine ⟨d,F,hF,?_⟩
  apply le_trans _ (h.bound w)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ hc
  rw [h.sum_sides, mul_sum]
  apply (add_le_add le_rfl hp).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  unfold price gapPrice
  apply sum_le_sum
  intro k _
  cases hu : useGap (d i) k <;> simp

variable {W : Type} [Fintype W] [DecidableEq W] [Nontrivial W]

/-- A choice of marked rails with one third of the total price or less suffices. -/
theorem tour (h : Gaps C M r) (hp : Protected (rail r)) (u : W) (L : E → List W)
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (c : W → W → ℝ) (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z)
    (hm : let w := fun z => c (portCity u L z) (portCity u L (C z))
          let t := fun e => 2 * line c (L e) + (tip C w (e,false) + tip C w (e,true))
          3 * (∑ e ∈ M, t e) ≤ ∑ e, t e) :
    ∃ l, IsTour u l ∧ pathCost c u l u ≤
      4/3 * ((∑ e, line c (L e)) + portSum u L C c / 2) := by
  let link := fun z => (portCity u L z,portCity u L (C z))
  let w := fun z => c (link z).1 (link z).2
  have hn (x y) : 0 ≤ c x y := by linarith only [cs x y,cz x,ct x y x]
  have hloc (z) : (link z).1 ∈ L (tags C z).1 ∧ (link z).2 ∈ L (tags C z).2 :=
    ⟨portCity_mem u L hL _,portCity_mem u L hL _⟩
  obtain ⟨d,F,hF,hcost⟩ := h.switches hp w (fun _ => hn _ _)
  obtain ⟨l,hl,hwalk⟩ := fixed_walk u L hcover hL (tags C) link hloc Mᶜ (sides C M r d) F
    (fun f => h.side_parity d (f ∘ portCity u L)) hF
  refine ⟨l,hl,(hwalk c cs cz ct).trans ?_⟩
  rw [compl_compl]
  let a := fun e => tip C w (e,false) + tip C w (e,true)
  change 3 * (∑ e ∈ M, (2 * line c (L e) + a e)) ≤ ∑ e, (2 * line c (L e) + a e) at hm
  conv_lhs at hm => rw [sum_add_distrib,← mul_sum]
  conv_rhs at hm => rw [sum_add_distrib,← mul_sum]
  change 6 * _ ≤ 4 * (∑ z, w z) + 3 * (∑ e ∈ M, a e) - ∑ e, a e at hcost
  change (∑ e, line c (L e)) + (∑ e ∈ M, line c (L e)) + (∑ z ∈ sides C M r d, w z)
      + 2 * (∑ z ∈ F, w z) ≤ 4/3 * ((∑ e, line c (L e)) + (∑ z, w z)/2)
  linarith only [hcost,hm]

#print axioms switches
#print axioms tour

end CircuitSwitch.Gaps
