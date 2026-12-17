import Mathlib.LinearAlgebra.Matrix.PosDef
import experiments.RoadCheck
import ModelCut
import LocalSpectralMargin

open CheckedWitness SpectralSwapMargin TSPRealTours

namespace RoadCheck

variable {n : ℕ}

/-- An integer direction gives an exact test for a negative value of the quadratic form. -/
theorem negative_refutes {r : Fin n → Fin n → ℤ} {v : Fin n → ℤ}
    (h : quadratic r v < 0) :
    ¬ Matrix.PosSemidef (Matrix.of fun i j => (r i j : ℝ)) := by
  intro hp
  have hnonneg := hp.2 (fun i => (v i : ℝ))
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial] at hnonneg
  simp only [quadratic, ← Fin.sum_univ_def] at h
  have : (∑ i, (v i : ℝ) * ∑ j, (r i j : ℝ) * (v j : ℝ)) < 0 := by exact_mod_cast h
  exact (not_lt_of_ge hnonneg) this

#print axioms negative_refutes

theorem direct_eq (c : Fin n → Fin n → Nat) (side dirty : Fin n → Bool) :
    direct c side dirty = checkDirect ⟨fun i j => c i j, side, dirty, none, none⟩ := by
  have h (a x b y : ℕ) :
      decide (a + b < x + y) = decide ((a : ℚ) + b < (x : ℚ) + y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact_mod_cast Iff.rfl
  have he (a b : ℕ) : decide (a = b) = decide ((a : ℚ) = b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [direct, checkDirect, checkSymm, he, h]

/-- The input table alone suffices for strict improvement. -/
theorem excludes {c reflected : Fin n → Fin n → Int} (hs : ∀ i j, c i j = c j i)
    {a b x z : Fin n} (h : star c reflected a b x = true)
    (hza : z ≠ a) (hzb : z ≠ b) (hzx : z ≠ x)
    (l : List (Fin n)) (ht : IsTour a l) (he : l.head? = some b ∨ l.getLast? = some b) :
    let q := fun i j => (c i j : ℝ)
    ∃ l', IsTour a l' ∧ pathCost q a l' a < pathCost q a l a := by
  intro q
  simp only [star, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine LocalSpectralMargin.local_star_excludes q q
    (fun i j => by simp [q, hs i j]) a b x z h.1.2.1 h.1.2.2 hza hzb hzx ?_ l ht he
  intro y ha hb hx
  have hy := h.2 y (List.mem_finRange y)
  simp [ha, hb, hx, improves] at hy
  have h₁ : q a x + q b y < q a b + q x y := by dsimp [q]; exact_mod_cast hy.1.1
  have h₂ : q a y + q b x < q a b + q x y := by dsimp [q]; exact_mod_cast hy.1.2
  simp only [sub_self, abs_zero, gain]
  rw [show q y x = q x y by simp [q, hs y x]]
  constructor <;> linarith

#print axioms direct_eq
#print axioms excludes

/-- The solver can limit the number of clean crossings to two. -/
theorem clean_limit (c : Fin n → Fin n → Nat) (side dirty : Fin n → Bool)
    (h : direct c side dirty = true) (r : Fin n) (l : List (Fin n)) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost (fun i j => (c i j : ℝ)) r l r ≤
      pathCost (fun i j => (c i j : ℝ)) r l' r) :
    ((SelectedCutTours.arcs r l r).toFinset.filter
      (fun e => side e.1 ≠ side e.2 ∧
        e.1 ∉ dirtySet dirty ∧ e.2 ∉ dirtySet dirty)).card ≤ 2 := by
  rw [direct_eq] at h
  exact clean_crossings_le_two_of_checkDirect _ h r l ht (by simpa [realCost] using ho)

#print axioms clean_limit

/- Keep the proposal fixed. The two tables must give different results. -/
#eval show IO Unit from do
  let labels := #[0,0,0,1,1,1]
  let t : Trial := ⟨Array.replicate 6 1048576, Array.replicate 6 0, Array.replicate 6 0,
    Array.replicate 6 (Array.replicate 8 0), #[labels], #[]⟩
  for (price, ok) in [(3, true), (1, false)] do
    let matrix := labels.map fun a => labels.map fun b => if a == b then 1 else price
    let verdict ← run matrix t
    unless verdict.accepted == #[ok] && verdict.potential == #[ok] do
      throw (IO.userError "The verdict must depend on the source table")

end RoadCheck
