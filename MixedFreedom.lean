import MixedAxes
import SquareHalves
import SquareRowParity

/-!
# Full changes on squares with other half edges

A tight cut can give a constraint on one square without a second square on a cut axis.
A pair cut gives the same constraint at the other partner.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} [Fintype V] [DecidableEq V]

theorem Frame.integer_price_half (h : Frame v x)
    (hhalf : ∀ u w, 0 < x u w → x u w < 1 → x u w = 1 / 2)
    (hn : 3 ≤ Fintype.card V) (f : V → Bool) :
    ∃ n : ℕ, price x f = (n : ℝ) := by
  classical
  let S := univ.filter fun u => f u = true
  let e (u w : V) : ℕ := if x u w = 0 then 0 else if x u w = 1 / 2 then 1 else 2
  have he (u w : V) : (e u w : ℝ) = 2 * x u w := by
    by_cases h0 : x u w = 0
    · simp [e,h0]
    by_cases h1 : x u w < 1
    · have hh := hhalf u w (lt_of_le_of_ne (h.feasible.nonneg u w) (Ne.symm h0)) h1
      norm_num [e,hh]
    have huw : u ≠ w := fun he => h0 (he ▸ h.feasible.diag_zero w)
    have hu := le_antisymm (HalfCuts.subtour_edge_le_one hn h.feasible huw) (le_of_not_gt h1)
    norm_num [e,hu]
  obtain ⟨k,hk⟩ := internal_even e (fun u w => by simp only [e,h.feasible.symm u w])
    (fun u => by simp [e,h.feasible.diag_zero]) S
  have hc : crossWeight x S S = (k : ℝ) := by
    have h' := congrArg Nat.cast (α := ℕ) (β := ℝ) hk
    simp only [Nat.cast_sum,Nat.cast_add,he,← mul_sum] at h'
    unfold crossWeight
    linarith
  have heq : price x f = ((2 * S.card : ℕ) : ℝ) - k := by
    have hd : fee f = CutObjectives.delta S := by
      funext a b
      simp [fee,CutObjectives.delta,S]
    change objective (fee f) x = _
    rw [hd,CutObjectives.objective_delta h.feasible.symm,
      cutWeight_eq_two_mul_card_sub h.feasible.row_sum S,hc]
    norm_num
  have hp : 0 ≤ price x f := by
    unfold price objective
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun a _ =>
      mul_nonneg (fee_nonneg f _ a) (h.feasible.nonneg _ a))
  rw [heq,sub_nonneg] at hp
  exact ⟨2 * S.card - k,by rw [Nat.cast_sub (by exact_mod_cast hp),heq]⟩

/-- A cut that fixes a square and has zero shift on each other square. -/
def Pins (v : I × Bool × Bool → V) (x : V → V → ℝ) (i : I) (f : V → Bool) : Prop :=
  price x f = 2 ∧ shift (view v f i) ≠ 0 ∧ ∀ j, j ≠ i → shift (view v f j) = 0

/-- A single nonzero change on a tight cut fixes the parameter of that square. -/
def Pinned (v : I × Bool × Bool → V) (x : V → V → ℝ) (i : I) : Prop :=
  ∃ f : V → Bool, Pins v x i f

/-- Each square belongs to a class of size three or more or to a class with a fixed parameter. -/
def Rigid (v : I × Bool × Bool → V) (x : V → V → ℝ) : Prop :=
  ∀ i, (∃ j k, j ≠ k ∧ Partner v x i j ∧ Partner v x i k) ∨
    ∃ j, (j = i ∨ Partner v x i j) ∧ Pinned v x j

theorem Frame.freedom_half [Fintype I] (h : Frame v x)
    (hhalf : ∀ u w, 0 < x u w → x u w < 1 → x u w = 1 / 2)
    (hn : 3 ≤ Fintype.card V) (ht : ¬ Rigid v x) :
    ∃ b : I → ℝ, (∀ i, b i = 0 ∨ b i = 1 ∨ b i = -1) ∧ (∃ i, b i ≠ 0) ∧
      ∀ f, PathSubtour.Nonconstant f →
        |∑ i, b i * shift (view v f i)| ≤ price x f - 2 := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp ht
  obtain ⟨hp,hq⟩ := not_or.mp hi
  apply h.freedom_at i hp (h.integer_price_half hhalf hn)
  intro f l hl hf hs
  have hnz : ∃ k, k ≠ l ∧ shift (view v f k) ≠ 0 := by
    by_contra! he
    exact hq ⟨l,hl,f,hf,hs,he⟩
  obtain ⟨k,hk,hs'⟩ := hnz
  obtain ⟨d,hd⟩ := (shift_cases _).resolve_left hs
  obtain ⟨e,he⟩ := (shift_cases _).resolve_left hs'
  exact ⟨k,⟨d,e,hk.symm,f,hf,hd,he⟩,hs'⟩

#print axioms Frame.integer_price_half
#print axioms Frame.freedom_half

end
end SquareAxes
