import SliceTrade
import DirectedSystems
import LayerMean

/-!
# Positive square tests with one exception

One set in a layer can have negative cut slack. The slack on each other set is one or more.
The signs on a cube of disjoint swaps cancel the square of each low-degree test.
-/

namespace DirectedGap
open Finset SubtourSquares

variable {V I : Type} [DecidableEq V] [Fintype I] {L d m : ℕ}

private theorem trade_zero (a : Finset (Fin L) → ℝ)
    (ha : ∀ D : Finset (Fin L), D.card ≤ 2*d →
      ∀ f : Finset (Fin L) → ℝ, (∀ R T, (∀ i ∈ D, i ∈ R ↔ i ∈ T) → f R = f T) →
      ∑ T ∈ (univ : Finset (Fin L)).powersetCard m, a T * f T = 0)
    (φ : V → Fin L) (R : Finset (Fin L) → V → V)
    (hr : ∀ S T v, (φ v ∈ S ↔ φ v ∈ T) → R S v = R T v)
    (A : I → Finset (V × V)) (w : I → ℝ) (hA : ∀ i, (A i).card ≤ d) :
    ∑ S ∈ (univ : Finset (Fin L)).powersetCard m,
      a S * (∑ i, w i * pointMoments (hit (R S)) (A i))^2 = 0 := by
  let F := fun S i => w i * pointMoments (hit (R S)) (A i)
  let B := fun i => (A i).image (fun e => φ e.1)
  have hF (i : I) (S T : Finset (Fin L)) (h : ∀ j ∈ B i, j ∈ S ↔ j ∈ T) :
      F S i = F T i := by
    apply congr_arg (w i * ·)
    unfold pointMoments
    refine prod_congr rfl fun e he => ?_
    simp only [hit,hr S T e.1 (h _ (mem_image_of_mem _ he))]
  change ∑ S ∈ (univ : Finset (Fin L)).powersetCard m, a S * (∑ i, F S i)^2 = 0
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have hb : (B i ∪ B j).card ≤ 2*d :=
    (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans (hA i))
      (card_image_le.trans (hA j))).trans (by omega))
  apply ha _ hb (fun S => F S j * F S i)
  intro S T h
  rw [hF i S T (fun t ht => h t (mem_union_left _ ht)),
    hF j S T (fun t ht => h t (mem_union_right _ ht))]

/-- The cut inequality holds on the mean of each square on this layer. -/
theorem slice_square (hm : 2*d < m) (hl : m + 2*d < L)
    (φ : V → Fin L) (R : Finset (Fin L) → V → V)
    (hr : ∀ S T v, (φ v ∈ S ↔ φ v ∈ T) → R S v = R T v)
    (A : I → Finset (V × V)) (w : I → ℝ) (hA : ∀ i, (A i).card ≤ d)
    (g : Finset (Fin L) → ℝ) (hg : ∀ S, 0 ≤ g S)
    (hdist : ∀ S, g S < 1 → ∀ T, T.card = S.card → T ≠ S → 2 ≤ g T) :
    let f := fun S => ∑ i, w i * pointMoments (hit (R S)) (A i)
    0 ≤ layerMean L m (fun S => f S ^ 2 * (g S - 1)) := by
  intro f
  let F := (univ : Finset (Fin L)).powersetCard m
  apply div_nonneg _ (by positivity)
  by_cases h : ∀ S ∈ F, 1 ≤ g S
  · exact sum_nonneg fun S hS => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h S hS))
  push_neg at h
  obtain ⟨S,hS,hlo⟩ := h
  have hcard := (mem_powersetCard.mp hS).2
  obtain ⟨a,hone,ha,htr⟩ := slice_trade hm hl S hcard
  have hz : ∑ T ∈ F, a T * f T ^ 2 = 0 := trade_zero a htr φ R hr A w hA
  calc
    _ = ∑ T ∈ F, -(a T * f T ^ 2) := by rw [sum_neg_distrib,hz,neg_zero]
    _ ≤ _ := by
      refine sum_le_sum fun T hT => ?_
      have hlower : -a T ≤ g T - 1 := by
        obtain rfl | hne := eq_or_ne T S
        · linarith [hg T]
        have ht := hdist S hlo T ((mem_powersetCard.mp hT).2.trans hcard.symm) hne
        linarith [(ha T).1]
      rw [← neg_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hlower (sq_nonneg _)

#print axioms slice_square

end DirectedGap
