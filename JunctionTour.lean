import PortJunction

/-!
# Distribution of tours on a junction of two pieces

Four edges connect the ports. The two sides can have arbitrary port endpoints.
The repair budget is one sixth on `B` and `C`. Each cut edge has its own allowance.
One distribution of tours obeys the bound for all symmetric metrics.
-/

namespace RailBridge.TwoPort
open Finset TSPRealTours FractionalCuts
variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

noncomputable def budget (B : Finset E) (C : Finset F) (κ : Port → ℝ) : E ⊕ F ⊕ Port → ℝ
  | .inl e => if e ∈ B then (1 : ℝ) / 6 else 0
  | .inr (.inl e) => if e ∈ C then (1 : ℝ) / 6 else 0
  | .inr (.inr i) => κ i

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem budget_sum (B : Finset E) (C : Finset F) (κ : Port → ℝ)
    (w : E ⊕ F ⊕ Port → ℝ) :
    ∑ e, budget B C κ e * w e =
      ((∑ e ∈ B, w (.inl e)) + ∑ e ∈ C, w (.inr (.inl e))) / 6 +
        ∑ p, κ p * w (.inr (.inr p)) := by
  have hsum :
      6 * ∑ e, budget B C κ e * w e =
        (∑ e ∈ B, w (.inl e)) + ((∑ e ∈ C, w (.inr (.inl e))) +
          6 * ∑ p, κ p * w (.inr (.inr p))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
      ← univ_inter B, ← filter_mem_eq_inter, sum_filter,
      ← univ_inter C, ← filter_mem_eq_inter, sum_filter]
    simp only [budget, zero_mul, sum_const_zero, add_zero, mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ B <;> simp [he]
    · congr 1
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ C <;> simp [he]
  linarith

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem junction_budget {κ : Port → ℝ}
    (hprice : ∀ (w : E ⊕ F ⊕ Port → ℝ), (∀ e, 0 ≤ w e) →
      ∃ s H : Finset (E ⊕ F ⊕ Port),
        EvenState (junction g a h b) s ∧ Connected (junction g a h b) (s ∪ H) ∧
        Connected (junction g a h b) (sᶜ ∪ H) ∧
        (∑ e ∈ H, w e) ≤ ((∑ e ∈ B, w (.inl e)) + ∑ e ∈ C, w (.inr (.inl e))) / 6 +
          ∑ p, κ p * w (.inr (.inr p)))
    (w : E ⊕ F ⊕ Port → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ s H : Finset (E ⊕ F ⊕ Port),
      EvenState (junction g a h b) s ∧ Connected (junction g a h b) (s ∪ H) ∧
      Connected (junction g a h b) (sᶜ ∪ H) ∧
      (∑ e ∈ H, w e) ≤ ∑ e, budget B C κ e * w e := by
  obtain ⟨s, H, he, hred, hblue, hcost⟩ := hprice w hw
  refine ⟨s, H, he, hred, hblue, ?_⟩
  rw [budget_sum]
  exact hcost

private theorem compl_budget_sum {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → ℝ) :
    (∑ e, (1 / 2 + if e ∈ S then (1 : ℝ) / 6 else 0) * f e) + (∑ e ∈ Sᶜ, f e) / 6 =
      2 / 3 * ∑ e, f e := by
  rw [← univ_inter Sᶜ, ← filter_mem_eq_inter, sum_filter, sum_div, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ S <;>
    simp only [mem_compl, he, not_true, not_false_eq_true, if_false, if_true] <;> ring

/-- One distribution of tours obeys the junction bound for all symmetric metrics. -/
theorem junction_tours_of_price {κ : Port → ℝ}
    (he : EvenState (junction g a h b) univ)
    (hprice : ∀ (w : E ⊕ F ⊕ Port → ℝ), (∀ e, 0 ≤ w e) →
      ∃ s H : Finset (E ⊕ F ⊕ Port),
        EvenState (junction g a h b) s ∧ Connected (junction g a h b) (s ∪ H) ∧
        Connected (junction g a h b) (sᶜ ∪ H) ∧
        (∑ e ∈ H, w e) ≤ ((∑ e ∈ B, w (.inl e)) + ∑ e ∈ C, w (.inr (.inl e))) / 6 +
          ∑ p, κ p * w (.inr (.inr p))) (r : V ⊕ W) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List (V ⊕ W)),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V ⊕ W → V ⊕ W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) +
        ((∑ e ∈ Bᶜ, c (.inl (g e).1) (.inl (g e).2)) +
         (∑ e ∈ Cᶜ, c (.inr (h e).1) (.inr (h e).2)) +
         (∑ j, c (.inl (a j)) (.inr (b j)))) / 6 ≤
          4 / 3 * objective c (graphPoint 4 (junction g a h b)) +
            ∑ j, κ j * c (.inl (a j)) (.inr (b j)) := by
  letI : Nontrivial (V ⊕ W) := ⟨⟨.inl (a (true,true)), .inr (b (true,true)), by simp⟩⟩
  have hp := junction_budget hprice
  obtain ⟨_, _, _, ha, _, _⟩ := hp (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨A, _, q, l, hq, ht, hl', hcost⟩ :=
    complementary_tours r (connected_mono ha (subset_univ _)) he hp
  refine ⟨A, inferInstance, q, l, hq, ht, hl', ?_⟩
  intro c cs cz cn ct
  refine (add_le_add (hcost c cs cz cn ct) le_rfl).trans_eq ?_
  rw [graphPoint_cost _ _ _ cs, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [junction, budget, add_zero, ← mul_sum]
  have hE := compl_budget_sum B fun e => c (.inl (g e).1) (.inl (g e).2)
  have hF := compl_budget_sum C fun e => c (.inr (h e).1) (.inr (h e).2)
  have hK :
      (∑ p, (1 / 2 + κ p) * c (.inl (a p)) (.inr (b p))) =
        1 / 2 * (∑ p, c (.inl (a p)) (.inr (b p))) +
        ∑ p, κ p * c (.inl (a p)) (.inr (b p)) := by
    simp_rw [add_mul, sum_add_distrib, ← mul_sum]
  push_cast
  linarith

/-- The three equal modes keep the full allowance on each port. -/
theorem junction_tours (hl : FourPort g a B) (hr : FourPort h b C) (r : V ⊕ W) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List (V ⊕ W)),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V ⊕ W → V ⊕ W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) +
        ((∑ e ∈ Bᶜ, c (.inl (g e).1) (.inl (g e).2)) +
         (∑ e ∈ Cᶜ, c (.inr (h e).1) (.inr (h e).2)) +
         (∑ j, c (.inl (a j)) (.inr (b j)))) / 6 ≤
          4 / 3 * objective c (graphPoint 4 (junction g a h b)) := by
  have hp := junction_tours_of_price (B := B) (C := C) (κ := fun _ => 0)
    (junction_even hl.total hr.total) (fun w hw => by
      obtain ⟨s,H,he,h₁,h₂,_,hc⟩ := junction_price hl hr w hw
      refine ⟨s,H,he,h₁,h₂,?_⟩
      simp only [zero_mul, sum_const_zero, add_zero]
      linarith) r
  simpa only [zero_mul, sum_const_zero, add_zero] using hp

#print axioms junction_tours_of_price
#print axioms junction_tours

end RailBridge.TwoPort
