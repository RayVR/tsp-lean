import TracePair
import TraceTour
import TraceExact

/-!
# Sharp use of the four edges in two parallel pairs

Each piece can give part of its even mass to the mode with one color.
The total use of the four edges equals that mass.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Bool → V} {h : F → W × W} {b : Bool → W}
    {B : Finset E} {C : Finset F}

/-- Each choice of cut allowances with sum at most one third gives a distribution. -/
theorem paired_reserve (hl : Piece g a B) (hr : Piece h b C)
    (κ : Port → ℝ) (hk : ∀ j, 0 ≤ κ j) (hs : (∑ j, κ j) ≤ 1 / 3) :
    let G := junction g (fun p => a p.1) h (fun p => b p.1)
    ∃ (I : Type) (_ : Fintype I) (z : I → ℝ) (T H : I → Finset (E ⊕ F ⊕ Port)),
      (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
      (∀ j, EvenState G (T j)) ∧ (∀ j, Connected G (T j ∪ H j)) ∧
      (∀ j, Connected G ((T j)ᶜ ∪ H j)) ∧ (∀ e, Use z H e ≤ budget B C κ e) ∧
      (∑ j, z j * singleColor (T j)) = ∑ i, κ i ∧
      (∀ i, Use z H (.inr (.inr i)) = κ i) := by
  let t := ∑ i, κ i
  let x : Fin 3 → ℝ := ![1 / 3 - t, 1 / 3, 1 / 3]
  have h0 : x 0 + t = 1 / 3 := sub_add_cancel _ _
  have h12 : x 1 + x 2 = 2 / 3 := by
    change (1 : ℝ) / 3 + 1 / 3 = 2 / 3
    norm_num
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    fin_cases i
    · exact sub_nonneg.mpr hs
    · norm_num [x]
    · norm_num [x]
  have hu : (∑ i, x i) + t = 1 := by rw [Fin.sum_univ_three]; linarith
  have hc : ∀ k, intact (some k) + intact (some k) ≤ 1 := by simp [intact]
  obtain ⟨I, _, z, T, H, hz, hz1, he, ha, hb, huse, hmono⟩ :=
    trace_distribution (hl.trace x t h0 h12) (hr.trace x t h0 h12) hx
      (sum_nonneg fun i _ => hk i) hu hc hk rfl
  exact ⟨I, inferInstance, z, T, H, hz, hz1, he, ha, hb, huse, hmono,
    exact_cut_use hz ha hb (fun i => huse (.inr (.inr i))) hmono⟩

#print axioms paired_reserve

end RailBridge.TwoPort
