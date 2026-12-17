import SparseCoordinates
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Short integer Euclidean coordinates

Sparse sign sums give a low-dimensional Euclidean model of a degree-five graph.
-/

namespace SparseEmbedding

open Finset

noncomputable section

/-- Euclidean distance between two integer coordinate vectors. -/
def integerDistance {V : Type*} {d : ℕ} (z : V → Fin d → ℤ) (u v : V) : ℝ :=
  Real.sqrt (∑ j, (((z u j : ℤ) : ℝ) - ((z v j : ℤ) : ℝ)) ^ 2)

/-- The scale for the sparse vectors. -/
def vectorScale (d : ℕ) : ℝ := Real.sqrt (8 * d)

theorem integerDistance_diag {V : Type*} {d : ℕ} (z : V → Fin d → ℤ) (u : V) :
    integerDistance z u u = 0 := by
  simp [integerDistance]

theorem integerDistance_symm {V : Type*} {d : ℕ} (z : V → Fin d → ℤ) (u v : V) :
    integerDistance z u v = integerDistance z v u := by
  unfold integerDistance
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem integerDistance_triangle {V : Type*} {d : ℕ} (z : V → Fin d → ℤ)
    (u v w : V) : integerDistance z u w ≤ integerDistance z u v + integerDistance z v w := by
  let p : V → EuclideanSpace ℝ (Fin d) := fun x ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ ((z x j : ℤ) : ℝ)
  have hp (x : V) (j : Fin d) : p x j = ((z x j : ℤ) : ℝ) := rfl
  have heq (x y : V) : integerDistance z x y = dist (p x) (p y) := by
    rw [EuclideanSpace.dist_eq]
    unfold integerDistance
    congr 1
    apply sum_congr rfl
    intro j _
    rw [hp, hp, Real.dist_eq, sq_abs]
  rw [heq, heq, heq]
  exact dist_triangle _ _ _

private theorem vectorScale_pos {d : ℕ} (hd : 1 ≤ d) : 0 < vectorScale d := by
  apply Real.sqrt_pos.2
  positivity

private theorem short_sum {L : Type*} [DecidableEq L] {d : ℕ}
    (q : L → Fin d → ℤ) (hq : ∀ a j, |q a j| = 1)
    (S : Finset L) (hS : S.card = 5) (j : Fin d) :
    |∑ a ∈ S, q a j| ≤ 5 := by
  calc
    |∑ a ∈ S, q a j| ≤ ∑ a ∈ S, |q a j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _a ∈ S, (1 : ℤ) := by
      apply sum_congr rfl
      intro a _
      exact hq a j
    _ = 5 := by simp [hS]

/-- Each degree-five graph has short integer coordinates with the specified distance bounds. -/
theorem exists_short_vectors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [_decAdj : DecidableRel G.Adj] (hG : ∀ v, G.degree v ≤ 5) :
    ∃ (d : ℕ) (z : V → Fin d → ℤ),
      1 ≤ d ∧
      (d : ℝ) ≤ 10 ^ 26 * (1 + Real.log (Fintype.card V + 5)) ∧
      (∀ v j, |z v j| ≤ 5) ∧ Function.Injective z ∧
      let c := integerDistance z
      let B := vectorScale d
      0 < B ∧ ∀ u v, u ≠ v →
        (1 - 1 / 10 ^ 9) * B ≤ c u v ∧
        (G.Adj u v → c u v ≤ (1 + 1 / 10 ^ 9) * B) ∧
        (¬ G.Adj u v → (11 / 10 : ℝ) * B ≤ c u v) := by
  classical
  obtain ⟨L, hLf, hLd, S, hL, hScard, hinter⟩ :=
    @labels V _ G _decAdj hG
  let m := Fintype.card L
  let d := codeDimension (Fintype.card V)
  let e : L ≃ Fin m := Fintype.equivFin L
  have hcode := code_condition (Fintype.card V) m hL
  obtain ⟨w, hw, hsep⟩ := separated_code m d codeError
    (sign_tail d codeError codeError_pos) hcode
  let q : L → Fin d → ℤ := fun a j ↦ if w (e a) j = 1 then 1 else -1
  have hq_cast (a : L) (j : Fin d) : ((q a j : ℤ) : ℝ) = w (e a) j := by
    rcases hw (e a) j with h | h
    · simp [q, h]
    · have hne : w (e a) j ≠ 1 := by rw [h]; norm_num
      unfold q
      rw [if_neg hne, h]
      norm_num
  have hq_abs (a : L) (j : Fin d) : |q a j| = 1 := by
    rcases hw (e a) j with h | h
    · simp [q, h]
    · have hne : w (e a) j ≠ 1 := by rw [h]; norm_num
      simp [q, hne]
  let z : V → Fin d → ℤ := fun v j ↦ ∑ a ∈ S v, q a j
  have hz_cast (v : V) (j : Fin d) : ((z v j : ℤ) : ℝ) =
      ∑ a ∈ S v, w (e a) j := by
    simp only [z, Int.cast_sum]
    apply sum_congr rfl
    intro a _
    exact hq_cast a j
  let wL : L → Fin d → ℝ := fun a j ↦ w (e a) j
  have hwnorm (a : L) : ∑ j, wL a j * wL a j = (d : ℝ) := by
    calc
      ∑ j, wL a j * wL a j = ∑ _j : Fin d, (1 : ℝ) := by
        apply sum_congr rfl
        intro j _
        rcases hw (e a) j with h | h <;> simp [wL, h]
      _ = d := by simp
  have hwsep : ∀ a b : L, a ≠ b → |∑ j, wL a j * wL b j| ≤ codeError * d := by
    intro a b hab
    exact hsep (e a) (e b) (fun h ↦ hab (e.injective h))
  have hsquare (u v : V) :
      ∑ j, (((z u j : ℤ) : ℝ) - ((z v j : ℤ) : ℝ)) ^ 2 =
        ∑ j, ((∑ a ∈ S u, wL a j) - (∑ b ∈ S v, wL b j)) ^ 2 := by
    apply sum_congr rfl
    intro j _
    rw [hz_cast, hz_cast]
  have herr (u v : V) :
      |(∑ j, (((z u j : ℤ) : ℝ) - ((z v j : ℤ) : ℝ)) ^ 2) -
        (10 - 2 * ((S u ∩ S v).card : ℝ)) * d| ≤ 100 * codeError * d := by
    rw [hsquare]
    exact distance_bound codeError_pos.le wL hwnorm hwsep (S u) (S v) (hScard u) (hScard v)
  have hd : 1 ≤ d := codeDimension_pos _
  have hB : 0 < vectorScale d := vectorScale_pos hd
  have hBsq : vectorScale d ^ 2 = 8 * (d : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hnonneg (u v : V) : 0 ≤
      ∑ j, (((z u j : ℤ) : ℝ) - ((z v j : ℤ) : ℝ)) ^ 2 := by positivity
  have hcsq (u v : V) : integerDistance z u v ^ 2 =
      ∑ j, (((z u j : ℤ) : ℝ) - ((z v j : ℤ) : ℝ)) ^ 2 :=
    Real.sq_sqrt (hnonneg u v)
  have hbounds : ∀ u v, u ≠ v →
      (1 - 1 / 10 ^ 9) * vectorScale d ≤ integerDistance z u v ∧
      (G.Adj u v → integerDistance z u v ≤ (1 + 1 / 10 ^ 9) * vectorScale d) ∧
      (¬ G.Adj u v → (11 / 10 : ℝ) * vectorScale d ≤ integerDistance z u v) := by
    intro u v huv
    have hi := hinter u v huv
    have he := herr u v
    by_cases ha : G.Adj u v
    · rw [if_pos ha] at hi
      rw [hi] at he
      norm_num [codeError] at he
      have hc0 : 0 ≤ integerDistance z u v := Real.sqrt_nonneg _
      have hlo0 : 0 ≤ (1 - 1 / 10 ^ 9 : ℝ) * vectorScale d := by positivity
      have hup0 : 0 ≤ (1 + 1 / 10 ^ 9 : ℝ) * vectorScale d := by positivity
      have hloSq : ((1 - 1 / 10 ^ 9 : ℝ) * vectorScale d) ^ 2 ≤
          integerDistance z u v ^ 2 := by
        rw [hcsq]
        rcases abs_le.mp he with ⟨he, _⟩
        calc
          ((1 - 1 / 10 ^ 9 : ℝ) * vectorScale d) ^ 2 =
              (1 - 1 / 10 ^ 9 : ℝ) ^ 2 * vectorScale d ^ 2 := by ring
          _ = (1 - 1 / 10 ^ 9 : ℝ) ^ 2 * (8 * (d : ℝ)) := by rw [hBsq]
          _ ≤ ∑ j, (((z u j : ℤ) : ℝ) - ((z v j : ℤ) : ℝ)) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ d by positivity]
      have hupSq : integerDistance z u v ^ 2 ≤
          ((1 + 1 / 10 ^ 9 : ℝ) * vectorScale d) ^ 2 := by
        rw [hcsq]
        rcases abs_le.mp he with ⟨_, he⟩
        calc
          ∑ j, (((z u j : ℤ) : ℝ) - ((z v j : ℤ) : ℝ)) ^ 2 ≤
              (1 + 1 / 10 ^ 9 : ℝ) ^ 2 * (8 * (d : ℝ)) := by
            nlinarith [show (0 : ℝ) ≤ d by positivity]
          _ = (1 + 1 / 10 ^ 9 : ℝ) ^ 2 * vectorScale d ^ 2 := by rw [hBsq]
          _ = ((1 + 1 / 10 ^ 9 : ℝ) * vectorScale d) ^ 2 := by ring
      exact ⟨(sq_le_sq₀ hlo0 hc0).mp hloSq,
        ⟨fun _ ↦ (sq_le_sq₀ hc0 hup0).mp hupSq, fun h ↦ (h ha).elim⟩⟩
    · rw [if_neg ha] at hi
      rw [hi] at he
      norm_num [codeError] at he
      have hc0 : 0 ≤ integerDistance z u v := Real.sqrt_nonneg _
      have hlo0 : 0 ≤ (1 - 1 / 10 ^ 9 : ℝ) * vectorScale d := by positivity
      have hfar0 : 0 ≤ (11 / 10 : ℝ) * vectorScale d := by positivity
      have hloSq : ((1 - 1 / 10 ^ 9 : ℝ) * vectorScale d) ^ 2 ≤
          integerDistance z u v ^ 2 := by
        rw [hcsq]
        rcases abs_le.mp he with ⟨he, _⟩
        calc
          ((1 - 1 / 10 ^ 9 : ℝ) * vectorScale d) ^ 2 =
              (1 - 1 / 10 ^ 9 : ℝ) ^ 2 * vectorScale d ^ 2 := by ring
          _ = (1 - 1 / 10 ^ 9 : ℝ) ^ 2 * (8 * (d : ℝ)) := by rw [hBsq]
          _ ≤ ∑ j, (((z u j : ℤ) : ℝ) - ((z v j : ℤ) : ℝ)) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ d by positivity]
      have hfarSq : ((11 / 10 : ℝ) * vectorScale d) ^ 2 ≤
          integerDistance z u v ^ 2 := by
        rw [hcsq]
        rcases abs_le.mp he with ⟨he, _⟩
        calc
          ((11 / 10 : ℝ) * vectorScale d) ^ 2 =
              (11 / 10 : ℝ) ^ 2 * vectorScale d ^ 2 := by ring
          _ = (11 / 10 : ℝ) ^ 2 * (8 * (d : ℝ)) := by rw [hBsq]
          _ ≤ ∑ j, (((z u j : ℤ) : ℝ) - ((z v j : ℤ) : ℝ)) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ d by positivity]
      exact ⟨(sq_le_sq₀ hlo0 hc0).mp hloSq,
        ⟨fun h ↦ (ha h).elim, fun _ ↦ (sq_le_sq₀ hfar0 hc0).mp hfarSq⟩⟩
  have hzinj : Function.Injective z := by
    intro u v huv
    apply Classical.byContradiction
    intro hne
    have hlo := (hbounds u v hne).1
    have hc : integerDistance z u v = 0 := by simp [integerDistance, huv]
    rw [hc] at hlo
    nlinarith
  refine ⟨d, z, hd, codeDimension_bound _, ?_, hzinj, hB, hbounds⟩
  intro v j
  exact short_sum q hq_abs (S v) (hScard v) j

#print axioms integerDistance_triangle
#print axioms exists_short_vectors

end

end SparseEmbedding
