import SupportClosure

/-!
# Connected interval covers

A connected zero-price graph covers each integer between two endpoint ranges.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

/-- A connected family of overlapping integer intervals covers every intermediate value. -/
theorem covers_between {V : Type} [Fintype V] [DecidableEq V]
    (l r : V → ℕ) (f : V → V → ℕ)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ i ∈ S, ∃ j ∉ S, f i j = 0)
    (hlink : ∀ i j, f i j = 0 → l j ≤ r i)
    (i j : V) (t : ℕ) (hi : l i ≤ t) (hj : t < r j) :
    ∃ v, l v ≤ t ∧ t < r v := by
  classical
  by_contra hex
  push_neg at hex
  let S := Finset.univ.filter fun a => r a ≤ t
  have hiS : i ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hex i hi⟩
  have hSne : S.Nonempty := ⟨i, hiS⟩
  have hjS : j ∉ S := by simp [S, Nat.not_le.mpr hj]
  have hSproper : S ≠ Finset.univ := by
    intro hS
    exact hjS (hS ▸ Finset.mem_univ j)
  obtain ⟨a, haS, b, hbS, hab⟩ := hconn S hSne hSproper
  have hra : r a ≤ t := (Finset.mem_filter.mp haS).2
  have hlb : l b ≤ t := (hlink a b hab).trans hra
  have hrb : t < r b := by
    have : ¬r b ≤ t := by
      intro hbt
      exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt⟩)
    omega
  exact (Nat.not_lt_of_ge (hex b hlb)) hrb

/-- Every proper cut has a zero-price edge when the symmetric objective is below two. -/
theorem low_price_connected {V : Type} [Fintype V] [DecidableEq V]
    {y : V → V → ℝ} (hy : SubtourFeasible y)
    (f : V → V → ℕ) (hf : ∀ i j, f i j = f j i)
    (hcost : objective (fun a b => (f a b : ℝ)) y < 2) :
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ i ∈ S, ∃ j ∉ S, f i j = 0 := by
  intro S hSne hSproper
  by_contra hex
  push_neg at hex
  have hpoint (a b : V) : delta S a b ≤ (f a b : ℝ) := by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [delta, ha, hb]
    · have hfpos : 1 ≤ f a b := by
        have hfne : f a b ≠ 0 := hex a ha b hb
        omega
      have hfpos' : (1 : ℝ) ≤ f a b := by exact_mod_cast hfpos
      simpa [delta, ha, hb] using hfpos'
    · have hfpos : 1 ≤ f a b := by
        have hfne : f a b ≠ 0 := by
          intro hzero
          exact hex b hb a ha (hf b a ▸ hzero)
        omega
      have hfpos' : (1 : ℝ) ≤ f a b := by exact_mod_cast hfpos
      simpa [delta, ha, hb] using hfpos'
    · simp [delta, ha, hb]
  have hobj := objective_mono hy hpoint
  rw [objective_delta hy.symm S] at hobj
  have hcut := hy.subtour S hSne hSproper
  linarith

#print axioms covers_between
#print axioms low_price_connected

end

end HalfCuts
