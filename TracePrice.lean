import TraceChoice
import TraceConnect

/-!
# Charge one repair for a cut of one color

The fourth mode uses one edge to connect the other color.
The total repair allowance on the four edges equals the mass of this mode.
A signed fee records that mass for the distribution theorem.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F} {x : Fin 3 → ℝ} {t : ℝ} {p q : Split → ℝ}

/-- The value is one for a cut of one color and zero for a cut with two colors. -/
noncomputable def singleColor (S : Finset (E ⊕ F ⊕ Port)) : ℝ :=
  if (∀ i, Sum.inr (Sum.inr i) ∈ S) ∨ (∀ i, Sum.inr (Sum.inr i) ∉ S) then 1 else 0

omit [Fintype E] [Fintype F] in
private lemma mixed_value (S : Finset E) (T : Finset F) (k : Fin 3) :
    singleColor (combine S T (cutSet k)) = 0 := by
  have he : (cutSet k)ᶜ.Nonempty := by fin_cases k <;> decide
  obtain ⟨j,hj⟩ := he
  have h₁ : Sum.inr (Sum.inr j) ∉ combine S T (cutSet k) := by
    simpa [combine] using (mem_compl.mp hj)
  have h₂ : Sum.inr (Sum.inr (false,false)) ∈ combine S T (cutSet k) := by simp [combine, cutSet]
  exact if_neg (fun h => h.elim (fun h => h₁ (h j)) (fun h => h _ h₂))

theorem trace_price (hl : TracePrices g a B x t p) (hr : TracePrices h b C x t q)
    (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t) (hu : (∑ i, x i) + t = 1)
    (hcompat : ∀ k, p (some k) + q (some k) ≤ 1)
    {κ : Port → ℝ} (hk : ∀ j, 0 ≤ κ j) (hs : ∑ j, κ j = t)
    (w : E ⊕ F ⊕ Port → ℝ) (hw : ∀ e, 0 ≤ w e) (u : ℝ) :
    ∃ s H, EvenState (junction g a h b) s ∧ Connected (junction g a h b) (s ∪ H) ∧
      Connected (junction g a h b) (sᶜ ∪ H) ∧
      (∑ e ∈ H, w e) + singleColor s * u ≤
        ((∑ e ∈ B, w (.inl e)) + ∑ e ∈ C, w (.inr (.inl e))) / 6 +
          (∑ j, κ j * w (.inr (.inr j))) + t * u := by
  let v (j : Port) := w (.inr (.inr j))
  obtain ⟨m, _, hmin⟩ := exists_min_image univ v univ_nonempty
  have hcost : t * (v m + u) ≤ (∑ j, κ j * v j) + t * u := by
    rw [mul_add, ← hs, sum_mul]
    exact add_le_add (sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hmin j hj) (hk j)) le_rfl
  obtain ⟨S, H, T, J, hchoice⟩ := select_trace hl hr hx ht hu hcompat
    (fun e => w (.inl e)) (fun e => w (.inr (.inl e)))
    (fun e => hw _) (fun e => hw _) (v m + u)
  rcases hchoice with ⟨k,hk₁,hk₂,hc⟩ | ⟨i,j,hi,hj,hij,hc⟩
  · refine ⟨combine S T (cutSet k), combine H J ∅, combine_even hk₁ hk₂, ?_, ?_, ?_⟩
    · rw [combine_union, union_empty]
      exact combine_connected hk₁.red hk₂.red ⟨(false,false), by simp [cutSet]⟩
    · rw [combine_compl, combine_union, union_empty]
      exact combine_connected hk₁.blue hk₂.blue (by fin_cases k <;> decide)
    · rw [sum_combine, sum_empty, add_zero, mixed_value, zero_mul, add_zero, add_assoc]
      exact hc.trans (add_le_add le_rfl hcost)
  · refine ⟨combine Sᶜ Tᶜ ∅, combine H J {m}, ?_, ?_, ?_, ?_⟩
    · intro f
      rw [sum_combine, sum_empty]
      simp only [junction]
      rw [hi.even (fun v => f (.inl v)), hj.even (fun w => f (.inr w)), zero_add, zero_add]
    · rw [combine_union, empty_union]
      exact combine_connected hi.blue hj.blue (singleton_nonempty m)
    · rw [combine_compl, compl_compl, compl_compl, compl_empty, combine_union,
        show (univ : Finset Port) ∪ {m} = univ by ext; simp]
      exact full_red_connected hi hj hij
    · have hm : singleColor (combine Sᶜ Tᶜ ∅) = 1 := by simp [singleColor, combine]
      rw [sum_combine, sum_singleton, hm, one_mul, add_assoc _ _ u]
      have hh := hc.trans (add_le_add le_rfl hcost)
      simpa only [v, add_assoc] using hh

#print axioms trace_price

end RailBridge.TwoPort
