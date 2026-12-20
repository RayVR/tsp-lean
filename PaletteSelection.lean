import PaletteMean
import ConnectorPrice

/-!
# Selection of one color pair

A weighted sum for pairs of distinct colors gives one pair below the bound.
A minimal completion for this pair is disjoint from the palette and has odd cuts.
-/

namespace RailBridge

open Finset

variable {V E K : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    (g : E → V × V) (χ : E → K)

theorem palette_select (hk : 4 ≤ Fintype.card K)
    (hg : Connected g univ)
    (hpart : PartitionBounds (fun _ : K × K => g) (palette χ)
      (paletteWeight (K := K)) (fun _ => 1/12))
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (Q : K → K → ℝ) (u : ℝ)
    (hQ : (∑ a : K, ∑ b : K, if a = b then 0 else Q a b) ≤
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1) * u) :
    ∃ (a b : K) (S : Finset E), a ≠ b ∧ Disjoint S (palette χ (a,b)) ∧
      (∀ R ⊆ S, R.Nonempty → ∃ f : V → Bool,
        (∀ i ∈ palette χ (a,b), f (g i).1 = f (g i).2) ∧
        Odd (R.filter fun i => f (g i).1 ≠ f (g i).2).card) ∧
      Connected g (S ∪ palette χ (a,b)) ∧
      (∑ e ∈ S, w e) + (∑ e ∈ palette χ (a,b), w e) / 2 + Q a b ≤
        4 / (3 * (Fintype.card K : ℝ)) * (∑ e, w e) + u := by
  have hk' : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hk
  have hk0 : (Fintype.card K : ℝ) ≠ 0 := by linarith
  have hk1 : (Fintype.card K : ℝ) - 1 ≠ 0 := by linarith
  have hPsum : (∑ p : K × K, paletteWeight p * ((∑ e ∈ palette χ p, w e) / 2)) =
      (1 / 4 : ℝ) * ∑ e, w e := by
    have h1 : (∑ p : K × K, paletteWeight p * ∑ e ∈ palette χ p, w e) =
        (1 / 2 : ℝ) * ∑ e, w e := by
      calc
        _ = ∑ p : K × K, ∑ e : E,
            (paletteWeight p * (if e ∈ palette χ p then 1 else 0)) * w e := by
          refine sum_congr rfl fun p _ => ?_
          rw [mul_sum, ← univ_inter (palette χ p), ← filter_mem_eq_inter, sum_filter]
          refine sum_congr rfl fun e _ => ?_
          by_cases he : e ∈ palette χ p <;> simp [he]
        _ = ∑ e : E, (∑ p : K × K,
            paletteWeight p * (if e ∈ palette χ p then 1 else 0)) * w e := by
          rw [sum_comm]
          refine sum_congr rfl fun e _ => by rw [sum_mul]
        _ = (1 / 2 : ℝ) * ∑ e, w e := by
          simp_rw [palette_incidence χ hk, ← mul_sum]
    have h2 : (∑ p : K × K, paletteWeight p * ((∑ e ∈ palette χ p, w e) / 2)) =
        (∑ p : K × K, paletteWeight p * ∑ e ∈ palette χ p, w e) / 2 := by
      rw [sum_div]
      refine sum_congr rfl fun p _ => by ring
    rw [h2, h1]
    ring
  have hQsum : (∑ p : K × K, paletteWeight p * Q p.1 p.2) ≤
      (Fintype.card K : ℝ) / 4 * u := by
    have h1 : (∑ p : K × K, paletteWeight p * Q p.1 p.2) =
        (1 / (4 * ((Fintype.card K : ℝ) - 1))) *
          ∑ a : K, ∑ b : K, if a = b then 0 else Q a b := by
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      by_cases hab : a = b <;> simp [paletteWeight, hab]
    rw [h1]
    have hpos : 0 ≤ 1 / (4 * ((Fintype.card K : ℝ) - 1)) :=
      div_nonneg zero_le_one (by linarith)
    calc
      _ ≤ (1 / (4 * ((Fintype.card K : ℝ) - 1))) *
            ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1) * u) :=
        mul_le_mul_of_nonneg_left hQ hpos
      _ = (Fintype.card K : ℝ) / 4 * u := by
        field_simp [hk1]
        ring
  let B := 4 / (3 * (Fintype.card K : ℝ)) * (∑ e, w e) + u
  have ht : 0 < ∑ p : K × K, paletteWeight p := by
    rw [palette_sum hk]
    positivity
  obtain ⟨⟨a, b⟩, S, hp, hst, hf, hc, hprice⟩ := select_connector g hg (palette χ)
    paletteWeight (paletteWeight_nonneg hk) ht _ hpart w hw (fun p => Q p.1 p.2) B (by
      rw [palette_sum hk, hPsum, ← mul_sum]
      refine (add_le_add_left hQsum _).trans (le_of_eq ?_)
      dsimp only [B]
      field_simp [hk0]
      ring)
  have hab : a ≠ b := by
    intro h
    simp [paletteWeight, h] at hp
  exact ⟨a, b, S, hab, hst, hf, hc, hprice⟩

#print axioms palette_select

end RailBridge
