import TracePrice
import RootBudget

/-!
# Full repair use on the four port edges

A cut of one color requires one or more repair edges.
If the sum of `κ` is equal to the total `singleColor` mass, `Use` on each port edge is equal to `κ`.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F} {x : Fin 3 → ℝ} {t : ℝ} {p q : Split → ℝ}

/-- If the sum of `κ` is equal to the `singleColor` mass, each port edge has `Use` equal to `κ`. -/
theorem exact_cut_use {I : Type} [Fintype I] {z : I → ℝ} {T H : I → Finset (E ⊕ F ⊕ Port)}
    (hz : ∀ j, 0 ≤ z j)
    (ha : ∀ j, Connected (junction g a h b) (T j ∪ H j))
    (hb : ∀ j, Connected (junction g a h b) ((T j)ᶜ ∪ H j))
    {κ : Port → ℝ} (hu : ∀ i, Use z H (.inr (.inr i)) ≤ κ i)
    (hmono : (∑ j, z j * singleColor (T j)) = ∑ i, κ i) :
    ∀ i, Use z H (.inr (.inr i)) = κ i := by
  let f : V ⊕ W → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hf : ∃ u v, f u ≠ f v := ⟨.inl (a (false, false)), .inr (b (false, false)), by simp [f]⟩
  let K : Finset (E ⊕ F ⊕ Port) := univ.image (fun i : Port => Sum.inr (Sum.inr i))
  have hk : ∀ e, f (junction g a h b e).1 ≠ f (junction g a h b e).2 → e ∈ K := by
    rintro (e | e | i) hdiff
    · simp [junction, f] at hdiff
    · simp [junction, f] at hdiff
    · exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
  have hres := cut_reserve (g := junction g a h b) f hf K hk z hz ha hb
  have hrhs : (∑ e ∈ K, Use z H e) = ∑ i : Port, Use z H (.inr (.inr i)) :=
    sum_image fun _ _ _ _ heq => Sum.inr.inj (Sum.inr.inj heq)
  have hge : (∑ i, κ i) ≤ ∑ i, Use z H (.inr (.inr i)) := by
    rw [← hmono, ← hrhs]
    refine le_trans (le_of_eq ?_) hres
    refine sum_congr rfl fun j _ => ?_
    simp only [singleColor, K, mem_image, mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, mul_ite, mul_one, mul_zero]
  intro i
  exact le_antisymm (hu i) <| not_lt.mp fun hlt =>
    not_lt_of_ge hge (sum_lt_sum (fun j _ => hu j) ⟨i, mem_univ i, hlt⟩)

#print axioms exact_cut_use

end RailBridge.TwoPort
