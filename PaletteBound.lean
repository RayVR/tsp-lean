import PaletteMean
import EightRank

/-!
# Partition bound for color pairs

A lower bound on color-pair cuts gives a partition bound of `1 / 12`
for the pair weights.
-/

namespace RailBridge

open Finset

variable {V E K : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    (g : E → V × V) (χ : E → K)

theorem palette_bound (hk : 4 ≤ Fintype.card K)
    (hg : Connected g univ)
    (hw : ∀ a b : K, a ≠ b → ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ palette χ (a,b), f (g e).1 = f (g e).2) →
      6 * (Fintype.card K - 2) ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card) :
    PartitionBounds (fun _ : K × K => g) (palette χ) (paletteWeight (K := K)) (fun _ => 1/12) := by
  let S : K × K → Finset E := fun p => if p.1 = p.2 then univ else palette χ p
  let A : K × K → Finset E := fun p => (palette χ p)ᶜ
  have hd : 0 < 3 * (Fintype.card K - 2) := by omega
  have hA : ∀ e : E,
      ∑ p : K × K, paletteWeight p * (if e ∈ A p then (1 : ℝ) else 0) ≤
        ((3 * (Fintype.card K - 2) : ℕ) : ℝ) / 12 := by
    intro e
    have hsplit :
        (∑ p : K × K, paletteWeight p * (if e ∈ palette χ p then (1 : ℝ) else 0)) +
          (∑ p : K × K, paletteWeight p * (if e ∈ A p then (1 : ℝ) else 0)) =
        ∑ p : K × K, paletteWeight p := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      by_cases he : e ∈ palette χ p
      · simp [A, he]
      · simp [A, he]
    have hsum : (∑ p : K × K, paletteWeight p) = (Fintype.card K : ℝ) / 4 :=
      palette_sum hk
    have hinc :
        (∑ p : K × K, paletteWeight p * (if e ∈ palette χ p then (1 : ℝ) else 0)) = 1 / 2 :=
      palette_incidence χ hk e
    have hcast :
        ((3 * (Fintype.card K - 2) : ℕ) : ℝ) / 12 = ((Fintype.card K : ℝ) - 2) / 4 := by
      have hk2 : 2 ≤ Fintype.card K := by omega
      push_cast [Nat.cast_sub hk2]
      ring
    linarith
  have hcut : ∀ (p : K × K) (z : V → Bool), PathSubtour.Nonconstant z →
      (∀ e ∈ S p, z (g e).1 = z (g e).2) →
      2 * (3 * (Fintype.card K - 2)) ≤
        ((A p).filter fun e => z (g e).1 ≠ z (g e).2).card +
          ∑ _i ∈ univ.filter (fun i : V => z i = true), (0 : ℕ) := by
    rintro ⟨a, b⟩ z hz hs
    by_cases hab : a = b
    · have hsu : ∀ e ∈ (univ : Finset E), z (g e).1 = z (g e).2 := by
        simpa [S, hab] using hs
      rcases hz with ⟨u, v, huv⟩
      exact False.elim (huv (hg z hsu u v))
    · have hsp : ∀ e ∈ palette χ (a, b), z (g e).1 = z (g e).2 := by
        simpa [S, hab] using hs
      have hfilt :
          ((A (a, b)).filter fun e => z (g e).1 ≠ z (g e).2) =
            (univ.filter fun e => z (g e).1 ≠ z (g e).2) := by
        ext e
        simp only [A, mem_filter, mem_compl, mem_univ, true_and, and_iff_right_iff_imp]
        intro hne he
        exact hne (hsp e he)
      rw [hfilt, sum_const_zero, add_zero]
      have h6 : 2 * (3 * (Fintype.card K - 2)) = 6 * (Fintype.card K - 2) := by omega
      rw [h6]
      exact hw a b hab z hz hsp
  have hS : PartitionBounds (fun _ : K × K => g) S (paletteWeight (K := K)) (fun _ => 1 / 12) :=
    CutParityLaw.Triangles.repair_rank (3 * (Fintype.card K - 2)) hd g S A
      (paletteWeight (K := K)) (paletteWeight_nonneg hk) hA (fun _ => 0) (by simp) hcut
  intro P f hf
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let f' : K × K → V → V := fun p v => if p.1 = p.2 then v₀ else f p v
  have hf' : ∀ (p : K × K) (e : E), e ∈ S p ∨ e ∉ P → f' p (g e).1 = f' p (g e).2 := by
    intro p e he
    by_cases hp : p.1 = p.2
    · simp [f', hp]
    · have he' : e ∈ palette χ p ∨ e ∉ P := by simpa [S, hp] using he
      simpa [f', hp] using hf p e he'
  have hbound := hS P f' hf'
  have hEq :
      (∑ p : K × K, paletteWeight p * (((univ.image (f p)).card - 1 : ℕ) : ℝ)) =
        ∑ p : K × K, paletteWeight p * (((univ.image (f' p)).card - 1 : ℕ) : ℝ) := by
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = p.2
    · simp [paletteWeight, hp]
    · have hfp : f' p = f p := by
        funext v
        simp [f', hp]
      rw [hfp]
  rw [hEq]
  exact hbound

#print axioms palette_bound

end RailBridge
