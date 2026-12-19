import StrictCuts
import PairInsertion
import CycleSquare

/-!
# Subtour feasibility from a walk budget

For a symmetric half-integral table with degree two and zero diagonal, each cut weight is integral.
A walk budget with ratio less than two forces each nontrivial cut weight to exceed one.
-/

namespace ChordLift

open Finset FractionalCuts RailBridge.Subdivision TourCertificate

variable {W : Type} [Fintype W] [DecidableEq W] {z : W → W → ℝ}

/-- A walk budget with ratio less than two suffices for all the subtour cuts. -/
theorem feasible_of_walks (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0)
    (h2 : ∀ i, ∑ j, z i j = 2) (hh : ∀ i j, ∃ m : ℕ, 2 * z i j = m)
    {n : ℕ} {C : ℝ} (hc : 0 < C) (hr : C < 2 * n) (hp : WalkPacking z n C) :
    SubtourFeasible z := by
  obtain ⟨f,_,hcut,hb⟩ := hp
  refine ⟨hs,hd,?_,TightChain.degree_eq_two_of_row_sum hd h2,?_⟩
  · intro i j
    obtain ⟨m,hm⟩ := hh i j
    linarith [Nat.cast_nonneg (α := ℝ) m]
  intro U hne hnu
  let g := fun i => decide (i ∈ U)
  have hn : PathSubtour.Nonconstant g := by
    obtain ⟨i,hi⟩ := hne
    have hn' : ∃ j, j ∉ U := by
      by_contra! hall
      exact hnu (eq_univ_of_forall hall)
    obtain ⟨j,hj⟩ := hn'
    exact ⟨i,j,by simp [g,hi,hj]⟩
  have ht : univ.filter (fun i => g i = true) = U := by ext; simp [g]
  have hf : univ.filter (fun i => g i = false) = Uᶜ := by ext; simp [g]
  have hle : 2 * (n:ℝ) ≤ C * cutWeight z U := by
    calc
      _ = ∑ _ : Fin n, (2:ℝ) := by simp [mul_comm]
      _ ≤ ∑ j, (railCut (f j) g : ℝ) := sum_le_sum fun j _ => by exact_mod_cast (hcut j g hn).1
      _ = ∑ i ∈ U, ∑ k ∈ Uᶜ, ((∑ j, f j i k : ℕ) : ℝ) := by
        simp only [railCut,ht,hf,Nat.cast_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ C * cutWeight z U := by
        simp only [cutWeight,crossWeight,mul_sum]
        exact sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j
  have h1 : 1 < cutWeight z U := by
    apply lt_of_mul_lt_mul_left _ hc.le
    rw [mul_one]
    exact hr.trans_le hle
  obtain ⟨m,hm⟩ := TightChain.crossWeight_self_nat hs hd hh U
  rw [cutWeight_eq_two_mul_card_sub h2,hm] at h1 ⊢
  have he : m + 1 < 2 * U.card := by
    have : (m:ℝ) + 1 < 2 * U.card := by linarith
    exact_mod_cast this
  have hl : (m:ℝ) + 2 ≤ 2 * U.card := by exact_mod_cast (show m + 2 ≤ 2 * U.card by omega)
  linarith

#print axioms feasible_of_walks

/-- The three walks also give a budget for the closed table.
Each uses a single copy of the edge between the two attachment vertices. -/
theorem ThreeStates.closed {a b : W} {t : Bool → Fin 3 → W → W → ℕ}
    (ht : ThreeStates a b
      (fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 0 else z i j) t)
    (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0)
    (h2 : ∀ i, ∑ j, z i j = 2) (hh : ∀ i j, ∃ m : ℕ, 2 * z i j = m)
    (hab : z a b = 1) : SubtourFeasible z ∧ WalkPacking z 3 4 := by
  have hn : a ≠ b := fun h => by subst b; rw [hd] at hab; norm_num at hab
  let f (s : Fin 3) (i j : W) := t false s i j + edgeUse a b i j
  have hf (s i j) : f s i j = f s j i := by
    exact congrArg₂ (· + ·) (ht.symm false s i j) (edgeUse_right_comm a b i j)
  have hwalk : WalkPacking z 3 4 := by
    refine ⟨f,hf,?_,?_⟩
    · intro s g hg
      refine SquareAxes.cut_count _ (hf s) ?_ ?_ g ?_
      · intro i
        by_cases h : i = a
        · simp [f,ht.diag,edgeUse,h,hn]
        simp [f,ht.diag,edgeUse,h]
      · intro i
        have hr := ht.parity false s i
        have hu : ∑ j, edgeUse a b i j = if i = a ∨ i = b then 1 else 0 := by
          by_cases h : i = a
          · simp [edgeUse,h,hn]
          simp [edgeUse,h,ite_and]
        simpa [f,sum_add_distrib,hu] using hr
      by_contra! h
      obtain ⟨i,j,hij⟩ := hg
      apply hij
      exact ht.connected false s g (fun u v hp => h u v (hp.trans_le (Nat.le_add_right _ _))) i j
    intro i j
    have h := ht.bound false i j
    by_cases h₁ : i = a ∧ j = b
    · rcases h₁ with ⟨rfl,rfl⟩
      simp at h
      simp [f,sum_add_distrib,hab,edgeUse,Ne.symm hn]
      linarith
    by_cases h₂ : i = b ∧ j = a
    · rcases h₂ with ⟨rfl,rfl⟩
      simp at h
      simp [f,sum_add_distrib,hs i j,hab,edgeUse,hn]
      linarith
    simpa [f,edgeUse,h₁,h₂] using h
  exact ⟨feasible_of_walks hs hd h2 hh (by norm_num) (by norm_num) hwalk,hwalk⟩

#print axioms ThreeStates.closed

end ChordLift
