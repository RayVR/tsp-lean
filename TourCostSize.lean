import RankSolver

namespace TourDecomposition

open Finset TSPRealTours SelectedCutTours

variable {V : Type*} [Fintype V]

/-- The input height bounds each reduced numerator magnitude and denominator. -/
def inputHeight (q : V → V → ℚ) : ℕ :=
  max 1 ((univ : Finset (V × V)).sup fun e =>
    max (q e.1 e.2).num.natAbs (q e.1 e.2).den)

theorem num_natAbs_le_inputHeight (q : V → V → ℚ) (u v : V) :
    (q u v).num.natAbs ≤ inputHeight q := by
  apply (Nat.le_max_left _ _).trans
  apply (Finset.le_sup (s := (univ : Finset (V × V)))
    (f := fun e => max (q e.1 e.2).num.natAbs (q e.1 e.2).den)
    (mem_univ (u, v))).trans
  exact Nat.le_max_right _ _

theorem den_le_inputHeight (q : V → V → ℚ) (u v : V) :
    (q u v).den ≤ inputHeight q := by
  apply (Nat.le_max_right _ _).trans
  apply (Finset.le_sup (s := (univ : Finset (V × V)))
    (f := fun e => max (q e.1 e.2).num.natAbs (q e.1 e.2).den)
    (mem_univ (u, v))).trans
  exact Nat.le_max_right _ _

private theorem divInt_add_same {a b d : ℤ} (hd : d ≠ 0) :
    Rat.divInt (a + b) d = Rat.divInt a d + Rat.divInt b d := by
  rw [Rat.divInt_eq_div, Rat.divInt_eq_div, Rat.divInt_eq_div]
  push_cast
  field_simp

/-- The product contains one input denominator for each ordered pair. -/
def commonDenominator (q : V → V → ℚ) : ℕ :=
  ∏ e : V × V, (q e.1 e.2).den

theorem den_dvd_commonDenominator (q : V → V → ℚ) (u v : V) :
    (q u v).den ∣ commonDenominator q := by
  unfold commonDenominator
  simpa using Finset.dvd_prod_of_mem (s := (univ : Finset (V × V)))
    (fun e => (q e.1 e.2).den) (mem_univ (u, v))

theorem commonDenominator_pos (q : V → V → ℚ) : 0 < commonDenominator q := by
  apply Finset.prod_pos
  intro e he
  exact Rat.den_pos _

def denominatorMultiplier (q : V → V → ℚ) (u v : V) : ℕ :=
  commonDenominator q / (q u v).den

def scaledPrice (q : V → V → ℚ) (G : Finset (V × V)) : ℤ :=
  ∑ e ∈ G, (q e.1 e.2).num * (denominatorMultiplier q e.1 e.2 : ℤ)

private theorem denominator_mul_multiplier (q : V → V → ℚ) (u v : V) :
    (q u v).den * denominatorMultiplier q u v = commonDenominator q := by
  exact Nat.mul_div_cancel' (den_dvd_commonDenominator q u v)

theorem divInt_scaledTerm (q : V → V → ℚ) (u v : V) :
    Rat.divInt ((q u v).num * (denominatorMultiplier q u v : ℤ))
      (commonDenominator q : ℤ) = q u v := by
  have hmul : (denominatorMultiplier q u v : ℤ) ≠ 0 := by
    have hpos : 0 < denominatorMultiplier q u v := by
      apply Nat.pos_of_ne_zero
      intro hzero
      have heq := denominator_mul_multiplier q u v
      rw [hzero, mul_zero] at heq
      have hD := commonDenominator_pos q
      omega
    exact_mod_cast (Nat.ne_of_gt hpos)
  calc
    Rat.divInt ((q u v).num * (denominatorMultiplier q u v : ℤ))
        (commonDenominator q : ℤ) =
        Rat.divInt ((q u v).num * (denominatorMultiplier q u v : ℤ))
          ((q u v).den * (denominatorMultiplier q u v : ℤ)) := by
            congr 2
            exact (denominator_mul_multiplier q u v).symm
    _ = Rat.divInt (q u v).num (q u v).den := Rat.divInt_mul_right hmul
    _ = q u v := Rat.divInt_self _

theorem rationalPrice_eq_divInt [DecidableEq V]
    (q : V → V → ℚ) (G : Finset (V × V)) :
    rationalPrice q G =
      Rat.divInt (scaledPrice q G) (commonDenominator q : ℤ) := by
  have hD : (commonDenominator q : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (commonDenominator_pos q))
  induction G using Finset.induction_on with
  | empty => simp [rationalPrice, scaledPrice, Rat.zero_divInt]
  | @insert e G he ih =>
      rw [rationalPrice, scaledPrice] at ih
      rw [rationalPrice, sum_insert he, scaledPrice, sum_insert he]
      rw [divInt_add_same hD, divInt_scaledTerm, ih]

theorem rationalPrice_den_dvd [DecidableEq V]
    (q : V → V → ℚ) (G : Finset (V × V)) :
    (rationalPrice q G).den ∣ commonDenominator q := by
  have h := Rat.den_dvd (scaledPrice q G) (commonDenominator q : ℤ)
  rw [← rationalPrice_eq_divInt q G] at h
  exact_mod_cast h

theorem scaledPrice_natAbs_le [DecidableEq V] (q : V → V → ℚ) (H : ℕ)
    (hnum : ∀ u v, (q u v).num.natAbs ≤ H) (G : Finset (V × V)) :
    (scaledPrice q G).natAbs ≤ G.card * H * commonDenominator q := by
  induction G using Finset.induction_on with
  | empty => simp [scaledPrice]
  | @insert e G he ih =>
      rw [scaledPrice, sum_insert he]
      refine (Int.natAbs_add_le _ _).trans ?_
      have hterm : ((q e.1 e.2).num *
          (denominatorMultiplier q e.1 e.2 : ℤ)).natAbs ≤
          H * commonDenominator q := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul (hnum e.1 e.2) (Nat.div_le_self _ _)
      calc
        ((q e.1 e.2).num * (denominatorMultiplier q e.1 e.2 : ℤ)).natAbs +
            (∑ x ∈ G, (q x.1 x.2).num *
              (denominatorMultiplier q x.1 x.2 : ℤ)).natAbs ≤
            H * commonDenominator q + G.card * H * commonDenominator q :=
              Nat.add_le_add hterm ih
        _ = (insert e G).card * H * commonDenominator q := by
          simp only [card_insert_of_not_mem he]
          ring

theorem commonDenominator_le_pow (q : V → V → ℚ) (H : ℕ)
    (hden : ∀ u v, (q u v).den ≤ H) :
    commonDenominator q ≤ H ^ (Fintype.card V * Fintype.card V) := by
  unfold commonDenominator
  calc
    (∏ e : V × V, (q e.1 e.2).den) ≤ ∏ _e : V × V, H := by
      apply Finset.prod_le_prod
      · intro e he
        exact Nat.zero_le _
      · intro e he
        exact hden e.1 e.2
    _ = H ^ (Fintype.card V * Fintype.card V) := by
      simp [Fintype.card_prod]

theorem rationalPrice_num_natAbs_le_scaled [DecidableEq V]
    (q : V → V → ℚ) (G : Finset (V × V)) :
    (rationalPrice q G).num.natAbs ≤ (scaledPrice q G).natAbs := by
  have hD : (commonDenominator q : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (commonDenominator_pos q))
  obtain ⟨m, hm, hscaled, hden⟩ :=
    Rat.divInt_num_den hD (rationalPrice_eq_divInt q G).symm
  have habs := congrArg Int.natAbs hscaled
  rw [Int.natAbs_mul] at habs
  calc
    (rationalPrice q G).num.natAbs ≤
        (rationalPrice q G).num.natAbs * m.natAbs :=
      Nat.le_mul_of_pos_right _ ((Int.natAbs_pos).mpr hm)
    _ = (scaledPrice q G).natAbs := habs.symm

private theorem partialCover_card_le [DecidableEq V] {G : Finset (V × V)}
    (hG : partialCover G) : G.card ≤ Fintype.card V := by
  have hs : (sources G).card = G.card := card_image_iff.mpr hG.1
  rw [← hs, ← card_univ]
  exact card_le_card (subset_univ _)

/-- The input size bounds the reduced numerator and denominator of each cover price. -/
theorem partialCover_rationalPrice_size [DecidableEq V]
    (q : V → V → ℚ) (H : ℕ)
    (hnum : ∀ u v, (q u v).num.natAbs ≤ H)
    (hden : ∀ u v, (q u v).den ≤ H)
    {G : Finset (V × V)} (hG : partialCover G) :
    (rationalPrice q G).den ≤ H ^ (Fintype.card V * Fintype.card V) ∧
      (rationalPrice q G).num.natAbs ≤
        Fintype.card V * H * H ^ (Fintype.card V * Fintype.card V) := by
  have hD := commonDenominator_le_pow q H hden
  constructor
  · exact (Nat.le_of_dvd (commonDenominator_pos q)
      (rationalPrice_den_dvd q G)).trans hD
  · calc
      (rationalPrice q G).num.natAbs ≤ (scaledPrice q G).natAbs :=
        rationalPrice_num_natAbs_le_scaled q G
      _ ≤ G.card * H * commonDenominator q := scaledPrice_natAbs_le q H hnum G
      _ ≤ Fintype.card V * H * commonDenominator q := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (partialCover_card_le hG))
      _ ≤ Fintype.card V * H * H ^ (Fintype.card V * Fintype.card V) :=
        Nat.mul_le_mul_left _ hD

theorem partialCover_rationalPrice_inputHeight [DecidableEq V]
    (q : V → V → ℚ) {G : Finset (V × V)} (hG : partialCover G) :
    (rationalPrice q G).den ≤
        inputHeight q ^ (Fintype.card V * Fintype.card V) ∧
      (rationalPrice q G).num.natAbs ≤ Fintype.card V * inputHeight q *
        inputHeight q ^ (Fintype.card V * Fintype.card V) :=
  partialCover_rationalPrice_size q (inputHeight q)
    (num_natAbs_le_inputHeight q) (den_le_inputHeight q) hG

/-- Each rational tour cost has the reduced magnitude bound for a full cover. -/
theorem tour_rationalPrice_inputHeight [LinearOrder V]
    (q : V → V → ℚ) (r : V) {l : List V} (hl : IsTour r l) :
    (rationalPrice q (arcs r l r).toFinset).den ≤
        inputHeight q ^ (Fintype.card V * Fintype.card V) ∧
      (rationalPrice q (arcs r l r).toFinset).num.natAbs ≤
        Fintype.card V * inputHeight q *
          inputHeight q ^ (Fintype.card V * Fintype.card V) :=
  partialCover_rationalPrice_inputHeight q (tour_cover hl).1

/-- The input height bounds each cost in the table. -/
theorem rankRunTable_rationalPrice_inputHeight [LinearOrder V]
    (q : V → V → ℚ) (r : V)
    (pass : Finset V → (Finset V × Finset V) → Bool)
    (A : Finset V → Finset (Finset V × Finset V))
    (hp : ∀ C p, pass C p = true ↔ p ∈ A C)
    {t : TreeBalance.BinTree V} {G : Finset (V × V)}
    (hG : G ∈ rankRunTable q r pass t) :
    (rationalPrice q G).den ≤
        inputHeight q ^ (Fintype.card V * Fintype.card V) ∧
      (rationalPrice q G).num.natAbs ≤ Fintype.card V * inputHeight q *
        inputHeight q ^ (Fintype.card V * Fintype.card V) :=
  partialCover_rationalPrice_inputHeight q (rankRunTable_valid q r pass A hp hG)

/-- The same reduced cost bound applies to the output of the exact solver. -/
theorem rankBestArcs_rationalPrice_inputHeight [LinearOrder V]
    (q : V → V → ℚ) (r : V)
    (pass : Finset V → (Finset V × Finset V) → Bool)
    (A : Finset V → Finset (Finset V × Finset V))
    (hp : ∀ C p, pass C p = true ↔ p ∈ A C)
    (t : TreeBalance.BinTree V) (hroot : (rankRootCovers q r pass t).Nonempty) :
    (rationalPrice q (rankBestArcs q r pass t)).den ≤
        inputHeight q ^ (Fintype.card V * Fintype.card V) ∧
      (rationalPrice q (rankBestArcs q r pass t)).num.natAbs ≤
        Fintype.card V * inputHeight q *
          inputHeight q ^ (Fintype.card V * Fintype.card V) := by
  have hbest := (rankBestArcs_spec q r pass t hroot).1
  have hrun : rankBestArcs q r pass t ∈ rankRunTable q r pass t :=
    (mem_filter.mp hbest).1
  exact rankRunTable_rationalPrice_inputHeight q r pass A hp hrun

#print axioms rationalPrice_eq_divInt
#print axioms partialCover_rationalPrice_size
#print axioms tour_rationalPrice_inputHeight
#print axioms rankRunTable_rationalPrice_inputHeight
#print axioms rankBestArcs_rationalPrice_inputHeight

end TourDecomposition
