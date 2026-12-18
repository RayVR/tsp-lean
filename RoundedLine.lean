import PairedPrices

/-!
# Integer cost bounds for a path of cuts

Give the two endpoint prices the same random shift before the floor operation.
Their differences satisfy the integer edge costs.
Each integral lower bound is at most the floor of the objective.
The mean gives the initial lower bound.
-/

namespace FractionalCuts
open Finset MeasureTheory CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem SubtourFeasible.round_difference (hx : SubtourFeasible x) (c : V → V → ℤ)
    (hs : ∀ a b, c a b = c b a) (u v : V → ℝ)
    (hb : ∀ a b, a ≠ b → u a - v b ≤ (c a b : ℝ)) (s t : V) :
    (⌈(∑ i, (u i - v i)) + (u t + v t) - (u s + v s)⌉ : ℝ) ≤
      objective (fun a b => (c a b : ℝ)) x := by
  let C := objective (fun a b => (c a b : ℝ)) x
  let f (i : V) (r : ℝ) := (⌊u i + r⌋ : ℝ)
  let g (i : V) (r : ℝ) := (⌊v i + r⌋ : ℝ)
  let F (r : ℝ) := (∑ i, (f i r - g i r)) + (f t r + g t r) - (f s r + g s r)
  have hi (r : ℝ) : F r ≤ (⌊C⌋ : ℝ) := by
    let a (i : V) := ⌊u i + r⌋
    let b (i : V) := ⌊v i + r⌋
    let Z := (∑ i, (a i - b i)) + (a t + b t) - (a s + b s)
    have hcast : (Z : ℝ) = F r := by simp [F,f,g,Z,a,b]
    have hz : (Z : ℝ) ≤ C := by
      rw [hcast]
      apply hx.difference (fun i j => (c i j : ℝ)) (fun i j => by simp only [hs i j])
        (fun i => f i r) (fun i => g i r)
      intro i j hne
      dsimp only [f,g]
      exact_mod_cast shift_diff (hb i j hne) r
    rw [← hcast]
    exact_mod_cast Int.le_floor.mpr hz
  let μ := volume.restrict (Set.Ico (0:ℝ) 1)
  have hf (i : V) : Integrable (f i) μ := (shifted_floor_mean _).1
  have hg (i : V) : Integrable (g i) μ := (shifted_floor_mean _).1
  have hd (i : V) (_ : i ∈ univ) :
      Integrable (fun r => f i r - g i r) μ := (hf i).sub (hg i)
  have hsum := integrable_finset_sum univ hd
  have hpair (i : V) : Integrable (fun r => f i r + g i r) μ := (hf i).add (hg i)
  have hfirst : Integrable (fun r => (∑ i, (f i r - g i r)) + (f t r + g t r)) μ :=
    hsum.add (hpair t)
  have hF : Integrable F μ := hfirst.sub' (hpair s)
  have hmean : (∫ r, F r ∂μ) =
      (∑ i, (u i - v i)) + (u t + v t) - (u s + v s) := by
    have hfu (i : V) : (∫ r, f i r ∂μ) = u i := (shifted_floor_mean _).2
    have hgv (i : V) : (∫ r, g i r ∂μ) = v i := (shifted_floor_mean _).2
    unfold F
    rw [integral_sub hfirst (hpair s),
      integral_add hsum (hpair t), integral_finset_sum univ hd,
      integral_add (hf s) (hg s), integral_add (hf t) (hg t)]
    simp_rw [integral_sub (hf _) (hg _), hfu, hgv]
  have hle : (∫ r, F r ∂μ) ≤ (⌊C⌋ : ℝ) := by
    exact (integral_mono hF (unit_constant ⌊C⌋).1 hi).trans_eq (unit_constant ⌊C⌋).2
  rw [hmean] at hle
  exact Int.le_floor.mp (Int.ceil_le.mpr hle)

/-- A path can have coordinates and vertex prices in ℝ. -/
theorem SubtourFeasible.round_line (hx : SubtourFeasible x) (c : V → V → ℤ)
    (hs : ∀ a b, c a b = c b a) (p z : V → ℝ)
    (hb : ∀ a b, a ≠ b → p a + p b + (z a - z b) ≤ (c a b : ℝ)) (s t : V) :
    (⌈2 * (∑ i, p i) + 2 * (z t - z s)⌉ : ℝ) ≤
      objective (fun a b => (c a b : ℝ)) x := by
  have h := hx.round_difference c hs (fun i => z i + p i) (fun i => z i - p i)
    (fun a b h => by dsimp; linarith [hb a b h]) s t
  have he (a : V) : z a + p a - (z a - p a) = 2 * p a := by ring
  simp_rw [he, ← mul_sum] at h
  convert h using 3
  ring

#print axioms SubtourFeasible.round_difference
#print axioms SubtourFeasible.round_line
end
end FractionalCuts
