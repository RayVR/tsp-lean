import IntegralAssignment
import UnitSteps
import CyclicAssignment

/-!
# Integer heights on unit distance pairs

A cyclic label at each city specifies two consecutive layers.
Each layer has an integer height function. The functions change
by at most one on each unit step. The largest total height drop
is the minimum cost of an assignment at these labels.
-/

namespace RailBridge.Layers
open Finset
noncomputable section

variable {V A : Type} [Fintype A] {s R : ℕ} {u : V → A → ℕ}
    {h : V → ZMod s}

/-- Only points within distance R of a city in the same layer
can have positive height. Thus each test has finite support. -/
structure UnitHeights (u : V → A → ℕ) (h : V → ZMod s) (R : ℕ)
    (F : ZMod s → (A → ℕ) → ℤ) : Prop where
  bounds : ∀ k x, 0 ≤ F k x ∧ F k x ≤ R
  unit : ∀ k x y, boxDist id x y = 1 → F k x ≤ F k y + 1
  near : ∀ k x, 0 < F k x → ∃ i, h i = k ∧ boxDist id x (u i) < R

variable [Fintype V]

/-- Total drop from each city's own layer to the next at its position. -/
def heightDrop (u : V → A → ℕ) (h : V → ZMod s) (F : ZMod s → (A → ℕ) → ℤ) : ℤ :=
  ∑ i, (F (h i) (u i) - F (h i + 1) (u i))

/-- Charge the height difference to the incoming arc of a permutation. -/
theorem UnitHeights.drop_le {F : ZMod s → (A → ℕ) → ℤ} (hf : UnitHeights u h R F)
    (σ : Equiv.Perm V) :
    heightDrop u h F ≤ ∑ i, (stepPrice (α := ℕ) (boxDist u) R h i (σ i) : ℤ) := by
  unfold heightDrop
  rw [sum_sub_distrib,← Equiv.sum_comp σ (fun i => F (h i) (u i)),← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have h₁ := (hf.bounds (h (σ i)) (u (σ i))).2
  have h₂ := (hf.bounds (h i + 1) (u i)).1
  unfold stepPrice
  split
  next he =>
    have hd := unit_lipschitz _ (hf.unit (h i + 1)) (u (σ i)) (u i)
    change F (h i + 1) (u (σ i)) ≤ F (h i + 1) (u i) + (boxDist u (σ i) i : ℤ) at hd
    rw [box_symm u (σ i) i] at hd
    rw [he] at h₁ ⊢
    omega
  omega

variable [Nonempty V] [DecidableEq V]

/-- Integral dual prices give heights with equality. On each layer use
the maximum of cones of slope one with centers in that layer. -/
theorem optimal_heights (u : V → A → ℕ) (h : V → ZMod s) (R : ℕ) :
    ∃ (F : ZMod s → (A → ℕ) → ℤ) (σ : Equiv.Perm V), UnitHeights u h R F ∧
      heightDrop u h F = ∑ i, (stepPrice (α := ℕ) (boxDist u) R h i (σ i) : ℤ) := by
  classical
  let c := stepPrice (boxDist u) R h
  obtain ⟨p,q,σ,hpq,htight⟩ := integral_assignment c
  obtain ⟨a,_,hmin⟩ := exists_min_image univ q univ_nonempty
  let d (k : ZMod s) (x : A → ℕ) (j : V) :=
    if h j = k then min (boxDist id x (u j)) R else R
  let peak (k : ZMod s) (x : A → ℕ) (j : V) : ℤ :=
    R + q a - ((d k x j : ℤ) + q j)
  choose m _ hm using fun k x => exists_max_image univ (peak k x) univ_nonempty
  let F (k : ZMod s) (x : A → ℕ) := peak k x (m k x)
  have hmax (k x j) : peak k x j ≤ F k x := hm k x j (mem_univ _)
  have htop (k x j) : peak k x j ≤ (R : ℤ) - d k x j := by
    have := hmin j (mem_univ _)
    unfold peak
    omega
  have hF : UnitHeights u h R F := by
    constructor
    · intro k x
      have ha : d k x a ≤ R := by unfold d; split <;> simp
      have hlo := hmax k x a
      unfold peak at hlo
      exact ⟨by omega,(htop k x _).trans (sub_le_self _ (by omega))⟩
    · intro k x y hxy
      let j := m k x
      have hd : d k y j ≤ d k x j + 1 := by
        have ht := box_triangle id y x (u j)
        rw [box_symm id y x,hxy] at ht
        unfold d
        split <;> omega
      apply le_trans _ (add_le_add_right (hmax k y j) 1)
      change peak k x j ≤ peak k y j + 1
      unfold peak
      omega
    · intro k x hx
      have hh := hx.trans_le (htop k x (m k x))
      refine ⟨m k x,?_⟩
      unfold d at hh
      split at hh
      · exact ⟨by assumption,by omega⟩
      omega
  refine ⟨F,σ,hF,le_antisymm (hF.drop_le σ) ?_⟩
  have hp (i) : p i - q i ≤ F (h i) (u i) - F (h i + 1) (u i) := by
    have h₁ := hmax (h i) (u i) i
    have h₀ : d (h i) (u i) i = 0 := by simp [d,box_self]
    unfold peak at h₁
    rw [h₀] at h₁
    let j := m (h i + 1) (u i)
    have h₂ : p i ≤ (d (h i + 1) (u i) j : ℤ) + q j := hpq i j
    change _ ≤ F (h i) (u i) - ((R : ℤ) + q a - ((d (h i + 1) (u i) j : ℤ) + q j))
    omega
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hp i)
  have he := sum_congr (s₁ := univ) rfl fun i _ => htight i
  rw [sum_add_distrib,Equiv.sum_comp σ] at he
  rw [sum_sub_distrib,he,add_sub_cancel_right]

#print axioms UnitHeights.drop_le
#print axioms optimal_heights

/-- At fixed labels the excess of one layer above the next measures
the exact price of the best permutation. -/
theorem cyclic_iff_heights {B : ℝ} :
    CyclicAssignment (fun i j => (boxDist u i j : ℝ)) s (R : ℝ) B ↔
      ∃ h : V → ZMod s, ∀ F, UnitHeights u h R F → (heightDrop u h F : ℝ) ≤ B := by
  have he (l : V → ZMod s) (σ : Equiv.Perm V) :
      (↑(∑ i, (stepPrice (α := ℕ) (boxDist u) R l i (σ i) : ℤ)) : ℝ) =
        ∑ i, stepPrice (fun i j => (boxDist u i j : ℝ)) (R : ℝ) l i (σ i) := by
    rw [Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [stepPrice]
  constructor
  · rintro ⟨l,M,hm,hb⟩
    obtain ⟨σ,hσ⟩ := perm_le_fractional
      (stepPrice (fun i j => (boxDist u i j : ℝ)) (R : ℝ) l) hm
    refine ⟨l,fun F hf => ?_⟩
    refine le_trans ?_ (hσ.trans hb)
    rw [← he]
    exact_mod_cast hf.drop_le σ
  rintro ⟨l,hf⟩
  obtain ⟨F,σ,hF,hh⟩ := optimal_heights u l R
  apply CyclicAssignment.of_perm l σ
  rw [← he,← hh]
  exact hf F hF

#print axioms cyclic_iff_heights

end
end RailBridge.Layers
