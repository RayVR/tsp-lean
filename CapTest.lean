import CapProject

/-!
# One price inequality after the addition of a triangle

The three triangle vertices have the same image after contraction.
The first port gives a red edge. The repairs use only other edges.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

/-- Only the three two-color modes on a shore with a triangle of ports. -/
def TriangleRule (n : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (g : E → V × V) (a : Port → V),
    Fintype.card V < n → RegularShore g (a ∘ numberPorts) →
      FourPort (cap g a) (capPort a) univ

/-- The first inequality alone on shores with all internal cuts of size three or more. -/
def ThreeRule (n : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (g : E → V × V) (a : Port → V),
    Fintype.card V ≤ n + 2 → Function.Injective a → RegularShore g (a ∘ numberPorts) →
    (∀ z, PathSubtour.Nonconstant z → 3 ≤ boundary g z) → FourPort g a univ

theorem ThreeRule.triangle {n : ℕ} (h : ThreeRule n) : TriangleRule n := by
  intro V E _ _ _ g a hn hg
  refine h _ _ ?_ ?_ (cap_regular hg) (cap_three hg)
  · rw [Fintype.card_sum, Fintype.card_fin]
    omega
  · rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> simp [capPort]

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Port → V}
    {W F : Type} [Fintype F] [Subsingleton W] [IsEmpty F]
    {h : F → W × W} {b : Port → W} [DecidableEq E] [DecidableEq F]

theorem cap_test (hf : FourPort (cap g a) (capPort a) univ)
    (w : E ⊕ F ⊕ Port → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ s H, EvenState (junction g a h b) s ∧ Connected (junction g a h b) (s ∪ H) ∧
      Connected (junction g a h b) (sᶜ ∪ H) ∧
      6 * (∑ e ∈ H, w e) + w (.inr (.inr (false, false))) ≤ ∑ e, w e := by
  have hw' : ∀ e, 0 ≤ capPrice w e := by
    rintro (e | i | i)
    · exact hw _
    · exact hw _
    · exact le_rfl
  obtain ⟨S, H, hS, hp⟩ := hf.price _ hw'
  let q := fun i => ∑ e ∈ H i, capPrice w e
  obtain ⟨i, _, hi⟩ := exists_min_image univ q univ_nonempty
  have hle : (∑ _ : Fin 3, q i) ≤ ∑ j, q j := sum_le_sum hi
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  push_cast at hle
  have hc := cap_connect (h := h) (b := b) (hS i)
  refine ⟨_, _, cap_parity (hS i), hc.1, hc.2, ?_⟩
  rw [cap_cost, ← cap_sum w]
  dsimp only [q] at hle
  linarith only [hle, hp]

#print axioms ThreeRule.triangle
#print axioms cap_test

end RailBridge.TwoPort
