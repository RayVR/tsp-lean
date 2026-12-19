import ColorRule
import PartitionCharge

/-!
# Partition bounds from four connected samples and two complementary samples

Four connected samples give a partition rank of zero.
Each part of a regular shore has a minimum outlet of four, and the root charge sum is four.
The two complementary samples give a rank sum that is less than or equal to half the active edge count.
-/

namespace CutParityLaw

open Finset RailBridge

noncomputable section

private theorem connected_rank_zero {I B : Type} [Fintype I] [Fintype B]
    [DecidableEq I] [DecidableEq B] [Nonempty I]
    {g : B → I × I} {Sx : Finset B} {f : I → I}
    (hc : Connected g Sx) (hf : ∀ e ∈ Sx, f (g e).1 = f (g e).2) :
    (univ.image f).card - 1 = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hconst : ∀ i : I, f i = f i₀ := by
    intro i
    let z : I → Bool := fun v => decide (f v = f i₀)
    have hz : ∀ e ∈ Sx, z (g e).1 = z (g e).2 := fun e he =>
      congrArg (fun q => decide (q = f i₀)) (hf e he)
    have heq := hc z hz i i₀
    have htrue : z i₀ = true := by simp [z]
    rw [htrue] at heq
    simpa [z] using heq
  have himage : univ.image f = {f i₀} := by
    ext j
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      exact hconst i
    · rintro rfl
      exact ⟨i₀, rfl⟩
  rw [himage, card_singleton]

/-- A regular shore gives `4 * (#parts - 1) ≤ 2 * |P \ Sx|` for each compatible partition. -/
theorem regular_partition_bound {I B : Type} [Fintype I] [Fintype B]
    [DecidableEq I] [DecidableEq B]
    {g : B → I × I} {a : Fin 4 → I} (hreg : RegularShore g a)
    {P Sx : Finset B} {f : I → I}
    (hf : ∀ e, e ∈ Sx ∨ e ∉ P → f (g e).1 = f (g e).2) :
    4 * ((univ.image f).card - 1) ≤ 2 * (P \ Sx).card := by
  by_cases hcard : (univ.image f).card ≤ 1
  · have hz : (univ.image f).card - 1 = 0 := Nat.sub_eq_zero_of_le hcard
    simp [hz]
  have hpart := RailBridge.partition_edges g f 4 (rootCharge a) (by
    intro j hj _
    obtain ⟨v, _, hv⟩ := mem_image.mp hj
    let z : I → Bool := fun i => decide (f i = j)
    have h4 : 4 ≤ outlet g a z := hreg.cut z ⟨v, by simp [z, hv]⟩
    rw [outlet_eq_filter_add_charge] at h4
    simpa only [z, decide_eq_true_eq] using h4) (lt_of_not_ge hcard)
  have hsum : ∑ i : I, rootCharge a i = 4 := sum_rootCharge a
  have hcross : (univ.filter fun e => f (g e).1 ≠ f (g e).2).card ≤ (P \ Sx).card := by
    refine card_le_card fun e he => ?_
    have hne : f (g e).1 ≠ f (g e).2 := (mem_filter.mp he).2
    refine mem_sdiff.mpr ⟨?_, fun heS => hne (hf e (Or.inl heS))⟩
    by_contra hnP
    exact hne (hf e (Or.inr hnP))
  omega

/-- Four connected samples and two complementary samples give the partition bound `1 / 12`. -/
theorem two_free_rank {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B] [Nonempty I]
    {g : B → I × I} {a : Fin 4 → I} (hreg : RegularShore g a)
    (S : Fin 3 × Bool → Finset B)
    (hc : ∀ x, x.1 ≠ 2 → Connected g (S x))
    (hr : ∀ e, e ∈ S (2,false) ↔ e ∉ S (2,true)) :
    PartitionBounds (fun _ : Fin 3 × Bool => g) S (fun _ => 1 / 6) (fun _ => 1 / 12) := by
  intro P f hf
  have hzero (x : Fin 3 × Bool) (hx : x.1 ≠ 2) :
      (univ.image (f x)).card - 1 = 0 :=
    connected_rank_zero (hc x hx) (fun e he => hf x e (Or.inl he))
  have hsum_left :
      (∑ x : Fin 3 × Bool, (1 / 6 : ℝ) * (((univ.image (f x)).card - 1 : ℕ) : ℝ)) =
        (1 / 6 : ℝ) * (((univ.image (f (2, true))).card - 1 : ℕ) : ℝ) +
        (1 / 6 : ℝ) * (((univ.image (f (2, false))).card - 1 : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_bool, hzero (0, false) (by decide), hzero (0, true) (by decide),
      hzero (1, false) (by decide), hzero (1, true) (by decide), Nat.cast_zero, mul_zero,
      zero_add]
  have hbf : 4 * ((univ.image (f (2, false))).card - 1) ≤ 2 * (P \ S (2, false)).card :=
    regular_partition_bound hreg (hf (2, false))
  have hbt : 4 * ((univ.image (f (2, true))).card - 1) ≤ 2 * (P \ S (2, true)).card :=
    regular_partition_bound hreg (hf (2, true))
  have hcomp : (P \ S (2, false)).card + (P \ S (2, true)).card = P.card := by
    have hf1 : P \ S (2, false) = P.filter (fun e => e ∈ S (2, true)) := by
      ext e
      simp [mem_sdiff, hr e]
    have hf2 : P \ S (2, true) = P.filter (fun e => e ∉ S (2, true)) := by
      ext e
      simp [mem_sdiff]
    rw [hf1, hf2]
    exact filter_card_add_filter_neg_card_eq_card (s := P) (p := fun e => e ∈ S (2, true))
  have hnat :
      2 * (((univ.image (f (2, false))).card - 1) + ((univ.image (f (2, true))).card - 1)) ≤
        P.card := by
    omega
  have hreal :
      (2 : ℝ) * ((((univ.image (f (2, false))).card - 1 : ℕ) : ℝ) +
        (((univ.image (f (2, true))).card - 1 : ℕ) : ℝ)) ≤ (P.card : ℝ) := by
    exact_mod_cast hnat
  rw [hsum_left]
  simp only [sum_const, nsmul_eq_mul]
  linarith

#print axioms regular_partition_bound
#print axioms two_free_rank

end
end CutParityLaw
