import PaletteMean
import SaturatedForest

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
  obtain ⟨F, hFconn, hFcost⟩ :=
    joint_fee (fun _ : K × K => hg) (paletteWeight_nonneg hk) hpart w hw
  have hFsum : (∑ p : K × K, paletteWeight p * ∑ e ∈ F p, w e) ≤ (1 / 12 : ℝ) * ∑ e, w e := by
    simpa only [← mul_sum] using hFcost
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
  let score : K × K → ℝ := fun p =>
    (∑ e ∈ F p, w e) + (∑ e ∈ palette χ p, w e) / 2 + Q p.1 p.2
  let bound : ℝ := 4 / (3 * (Fintype.card K : ℝ)) * (∑ e, w e) + u
  have htot : (∑ p : K × K, paletteWeight p * score p) ≤
      ∑ p : K × K, paletteWeight p * bound := by
    calc
      (∑ p : K × K, paletteWeight p * score p)
        = (∑ p : K × K, paletteWeight p * ∑ e ∈ F p, w e) +
          (∑ p : K × K, paletteWeight p * ((∑ e ∈ palette χ p, w e) / 2)) +
          (∑ p : K × K, paletteWeight p * Q p.1 p.2) := by
          simp only [score, mul_add, sum_add_distrib]
      _ ≤ (1 / 12 : ℝ) * (∑ e, w e) + (1 / 4 : ℝ) * (∑ e, w e) +
          (Fintype.card K : ℝ) / 4 * u := by
          linarith [hFsum, hPsum, hQsum]
      _ = ((Fintype.card K : ℝ) / 4) * bound := by
          simp only [bound]
          field_simp [hk0]
          ring
      _ = (∑ p : K × K, paletteWeight p) * bound := by
          rw [palette_sum hk]
      _ = ∑ p : K × K, paletteWeight p * bound := sum_mul _ _ _
  have hex : ∃ p : K × K, p.1 ≠ p.2 ∧ score p ≤ bound := by
    by_contra! hall
    have h1lt : 1 < Fintype.card K := by omega
    obtain ⟨a₀, b₀, hab₀⟩ := Fintype.exists_pair_of_one_lt_card h1lt
    have hlt : (∑ p : K × K, paletteWeight p * bound) <
        ∑ p : K × K, paletteWeight p * score p := by
      refine sum_lt_sum (fun p _ => ?_) ⟨(a₀, b₀), mem_univ _, ?_⟩
      · by_cases h : p.1 = p.2
        · simp [paletteWeight, h]
        · exact (mul_lt_mul_of_pos_left (hall p h) (paletteWeight_pos hk p h)).le
      · exact mul_lt_mul_of_pos_left (hall (a₀, b₀) hab₀) (paletteWeight_pos hk (a₀, b₀) hab₀)
    exact not_lt_of_ge htot hlt
  obtain ⟨⟨a, b⟩, hab, hscore⟩ := hex
  obtain ⟨S, hSsub, hSconn, hSmin⟩ := exists_minimal_connecting (hFconn (a, b))
  have hdisj : Disjoint S (palette χ (a, b)) := by
    refine disjoint_left.mpr fun e heS heP => hSmin e heS ?_
    have heq : S.erase e ∪ palette χ (a, b) = S ∪ palette χ (a, b) := by
      ext x
      simp only [mem_union, mem_erase]
      constructor
      · rintro (⟨_, hxS⟩ | hxP)
        · exact Or.inl hxS
        · exact Or.inr hxP
      · rintro (hxS | hxP)
        · by_cases hxe : x = e
          · exact Or.inr (hxe ▸ heP)
          · exact Or.inl ⟨hxe, hxS⟩
        · exact Or.inr hxP
    rwa [heq]
  have hSw : (∑ e ∈ S, w e) ≤ ∑ e ∈ F (a, b), w e :=
    sum_le_sum_of_subset_of_nonneg hSsub fun e _ _ => hw e
  dsimp only [score, bound] at hscore
  exact ⟨a, b, S, hab, hdisj,
    fun R hR hne => minimal_odd_cut hSconn hSmin hR hne,
    hSconn, by linarith [hSw, hscore]⟩

#print axioms palette_select

end RailBridge
