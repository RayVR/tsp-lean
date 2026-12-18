import ZigzagConnector
import RailTour
import RailLower

/-!
# The average of three rail bounds

The three cyclic rail bounds combine into the base value and the jump value.
-/

namespace RailMixture

open Finset FractionalCuts TSPRealTours
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The first city after the head of a rail. -/
def N (r : V) (L : Fin 3 → List V) (i : Fin 3) : V :=
  ((L i).drop 1).headD r

/-- The first city before the last city of a rail. -/
def P (r : V) (L : Fin 3 → List V) (i : Fin 3) : V :=
  ((L i).reverse.drop 1).headD r

/-- The base cost uses the three rails and the two endpoint triangles. -/
def averageBase (r : V) (c : V → V → ℝ) (L : Fin 3 → List V) : ℝ :=
  (∑ i, line c (L i)) +
    (c ((L 0).headD r) ((L 1).headD r) +
      c ((L 0).headD r) ((L 2).headD r) +
      c ((L 1).headD r) ((L 2).headD r) +
      c ((L 0).getLast?.getD r) ((L 1).getLast?.getD r) +
      c ((L 0).getLast?.getD r) ((L 2).getLast?.getD r) +
      c ((L 1).getLast?.getD r) ((L 2).getLast?.getD r)) / 2

/-- The jump cost uses skipped rail edges and all directed adjacent-end pairs. -/
def averageJump (r : V) (c : V → V → ℝ) (L : Fin 3 → List V) : ℝ :=
  (∑ i, skip c (L i)) +
    (c (N r L 0) ((L 1).headD r) + c (N r L 0) ((L 2).headD r) +
      c (N r L 1) ((L 0).headD r) + c (N r L 1) ((L 2).headD r) +
      c (N r L 2) ((L 0).headD r) + c (N r L 2) ((L 1).headD r) +
      c (P r L 0) ((L 1).getLast?.getD r) +
      c (P r L 0) ((L 2).getLast?.getD r) +
      c (P r L 1) ((L 0).getLast?.getD r) +
      c (P r L 1) ((L 2).getLast?.getD r) +
      c (P r L 2) ((L 0).getLast?.getD r) +
      c (P r L 2) ((L 1).getLast?.getD r)) / 2

omit [Fintype V] [DecidableEq V] in
private theorem connector_sum_default (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) (r y z w t : V)
    (L : List V) (hL : 2 ≤ L.length) :
    (∑ q ∈ range (L.length + 1),
      (link c y z (L.take q) + link c w t (L.drop q).reverse)) =
      c y z + c w t +
      (1 + (((L.length - 1 : ℕ) : ℝ) / 2)) *
        (c y (L.headD r) + c (L.headD r) z +
          c w (L.getLast?.getD r) + c (L.getLast?.getD r) t) +
      ((((L.length - 1 : ℕ) : ℝ) / 2)) *
        (c y ((L.drop 1).headD r) + c ((L.drop 1).headD r) z +
          c w ((L.reverse.drop 1).headD r) +
          c ((L.reverse.drop 1).headD r) t) +
      2 * line c L + ((L.length - 1 : ℕ) : ℝ) * skip c L := by
  obtain ⟨a₀, a₁, R, hfront⟩ : ∃ a₀ a₁ R, L = a₀ :: a₁ :: R := by
    cases L with
    | nil => simp at hL
    | cons a L =>
        cases L with
        | nil => simp at hL
        | cons b R => exact ⟨a, b, R, rfl⟩
  obtain ⟨aLast, aPen, S, hback⟩ :
      ∃ aLast aPen S, L.reverse = aLast :: aPen :: S := by
    cases h : L.reverse with
    | nil =>
        have hlen := congrArg List.length h
        simp at hlen
        rw [hlen] at hL
        norm_num at hL
    | cons a Lr =>
        cases Lr with
        | nil =>
            have hlen := congrArg List.length h
            simp at hlen
            omega
        | cons b S => exact ⟨a, b, S, rfl⟩
  have hsum := connector_sum c hc y z w t a₀ a₁ aPen aLast L R S L.length
    rfl hL hfront hback
  have ha₀ : a₀ = L.headD r := by rw [hfront]; rfl
  have ha₁ : a₁ = (L.drop 1).headD r := by rw [hfront]; rfl
  have hrevhead : L.reverse.headD r = L.getLast?.getD r := by
    have hne : L ≠ [] := by intro h; simp [h] at hL
    rw [← List.dropLast_append_getLast hne]
    simp [List.headD]
  have haLast : aLast = L.getLast?.getD r := by
    rw [← hrevhead, hback]
    rfl
  have haPen : aPen = (L.reverse.drop 1).headD r := by
    rw [hback]
    rfl
  rw [ha₀, ha₁, haLast, haPen] at hsum
  simpa only [List.reverse_drop] using hsum

private def railBound (r : V) (c : V → V → ℝ)
    (I J K : List V) : ℝ :=
  ((I.length + 1 : ℕ) : ℝ) * (line c J + line c K) +
    (c (J.headD r) (K.headD r) + c (J.getLast?.getD r) (K.getLast?.getD r) +
    (1 + (((I.length - 1 : ℕ) : ℝ) / 2)) *
      (c (J.headD r) (I.headD r) + c (I.headD r) (K.headD r) +
        c (J.getLast?.getD r) (I.getLast?.getD r) +
        c (I.getLast?.getD r) (K.getLast?.getD r)) +
    ((((I.length - 1 : ℕ) : ℝ) / 2)) *
      (c (J.headD r) ((I.drop 1).headD r) + c ((I.drop 1).headD r) (K.headD r) +
        c (J.getLast?.getD r) ((I.reverse.drop 1).headD r) +
        c ((I.reverse.drop 1).headD r) (K.getLast?.getD r)) +
    2 * line c I + ((I.length - 1 : ℕ) : ℝ) * skip c I)

private theorem summed_rail (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) (r : V) (m : ℝ)
    (hmin : ∀ l, IsTour r l → m ≤ pathCost c r l r)
    (I J K : List V) (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length) (hK : 2 ≤ K.length)
    (hn : (I ++ J ++ K).Nodup) (hcover : ∀ v : V, v ∈ I ++ J ++ K) :
    ((I.length + 1 : ℕ) : ℝ) * m ≤
      railBound r c I J K := by
  have hq (q : ℕ) (hq : q ∈ range (I.length + 1)) :
      m ≤ line c J + line c K +
        link c (J.headD r) (K.headD r) (I.take q) +
        link c (J.getLast?.getD r) (K.getLast?.getD r) (I.drop q).reverse :=
    rail_tour c hc r m hmin I J K hJ hK hn hcover q (by
      have := mem_range.mp hq
      omega)
  have hsum := sum_le_sum fun q hq' ↦ hq q hq'
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hconn := connector_sum_default c hc r (J.headD r) (K.headD r)
    (J.getLast?.getD r) (K.getLast?.getD r) I hI
  calc
    ((I.length + 1 : ℕ) : ℝ) * m ≤
        ∑ q ∈ range (I.length + 1),
          ((line c J + line c K) +
            (link c (J.headD r) (K.headD r) (I.take q) +
              link c (J.getLast?.getD r) (K.getLast?.getD r) (I.drop q).reverse)) := by
      simpa only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        add_assoc] using hsum
    _ = ((I.length + 1 : ℕ) : ℝ) * (line c J + line c K) +
        ∑ q ∈ range (I.length + 1),
          (link c (J.headD r) (K.headD r) (I.take q) +
            link c (J.getLast?.getD r) (K.getLast?.getD r) (I.drop q).reverse) := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      ring
    _ = _ := by rw [hconn]; rfl

/-- The three cyclic rail bounds give the convex combination of the base and
jump costs. The jump coefficient is the reciprocal of `pathBase (p L)`. -/
theorem rail_average (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (r : V) (m : ℝ)
    (hmin : ∀ l, IsTour r l → m ≤ pathCost c r l r)
    (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (hn : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v : V, v ∈ L 0 ++ L 1 ++ L 2) :
    m ≤ (1 - 1 / pathBase (p L)) * averageBase r c L +
      (1 / pathBase (p L)) * averageJump r c L := by
  have hperm₁ : (L 1 ++ L 2 ++ L 0).Perm (L 0 ++ L 1 ++ L 2) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm : ((L 1 ++ L 2) ++ L 0).Perm (L 0 ++ (L 1 ++ L 2)))
  have hperm₂ : (L 2 ++ L 0 ++ L 1).Perm (L 0 ++ L 1 ++ L 2) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm : (L 2 ++ (L 0 ++ L 1)).Perm ((L 0 ++ L 1) ++ L 2))
  have hn₁ : (L 1 ++ L 2 ++ L 0).Nodup := hperm₁.nodup_iff.mpr hn
  have hn₂ : (L 2 ++ L 0 ++ L 1).Nodup := hperm₂.nodup_iff.mpr hn
  have hc₁ (v : V) : v ∈ L 1 ++ L 2 ++ L 0 := hperm₁.mem_iff.mpr (hcover v)
  have hc₂ (v : V) : v ∈ L 2 ++ L 0 ++ L 1 := hperm₂.mem_iff.mpr (hcover v)
  have h₀ := summed_rail c hc r m hmin (L 0) (L 1) (L 2)
    (hL 0) (hL 1) (hL 2) hn hcover
  have h₁ := summed_rail c hc r m hmin (L 1) (L 2) (L 0)
    (hL 1) (hL 2) (hL 0) hn₁ hc₁
  have h₂ := summed_rail c hc r m hmin (L 2) (L 0) (L 1)
    (hL 2) (hL 0) (hL 1) hn₂ hc₂
  let s : ℝ := 1 / pathBase (p L)
  have hp (i : Fin 3) : 0 < (p L i : ℝ) := by
    exact_mod_cast (show 0 < p L i by unfold p; have := hL i; omega)
  have hb : 0 < pathBase (p L) := by
    unfold pathBase
    exact sum_pos (fun i _ ↦ by positivity) ⟨0, mem_univ 0⟩
  have hs : 0 < s := one_div_pos.mpr hb
  have hw₀ := mul_le_mul_of_nonneg_left h₀ (le_of_lt (div_pos hs (hp 0)))
  have hw₁ := mul_le_mul_of_nonneg_left h₁ (le_of_lt (div_pos hs (hp 1)))
  have hw₂ := mul_le_mul_of_nonneg_left h₂ (le_of_lt (div_pos hs (hp 2)))
  have hbase : s * pathBase (p L) = 1 := by
    unfold s
    exact one_div_mul_cancel (ne_of_gt hb)
  have hpLen (i : Fin 3) : (((L i).length - 1 : ℕ) : ℝ) =
      ((L i).length : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := hL i; omega)]
    norm_num
  have hstep (i : Fin 3) : (((L i).length - 1 : ℕ) : ℝ) =
      (p L i : ℝ) := by rfl
  have hlen (i : Fin 3) : (((L i).length + 1 : ℕ) : ℝ) =
      (p L i : ℝ) + 2 := by
    unfold p
    rw [Nat.cast_add, Nat.cast_one, hpLen]
    ring
  have hcoef :
      s / (p L 0 : ℝ) * (((L 0).length + 1 : ℕ) : ℝ) +
        s / (p L 1 : ℝ) * (((L 1).length + 1 : ℕ) : ℝ) +
        s / (p L 2 : ℝ) * (((L 2).length + 1 : ℕ) : ℝ) = 1 := by
    have hfrac (i : Fin 3) :
        s / (p L i : ℝ) * ((p L i : ℝ) + 2) =
          s * (1 + 2 / (p L i : ℝ)) := by
      field_simp [ne_of_gt (hp i)]
    calc
      _ = s * pathBase (p L) := by
        rw [hlen 0, hlen 1, hlen 2]
        unfold pathBase
        rw [Fin.sum_univ_three]
        rw [hfrac 0, hfrac 1, hfrac 2]
        ring
      _ = 1 := hbase
  calc
    m = s / (p L 0 : ℝ) * (((L 0).length + 1 : ℕ) : ℝ) * m +
        s / (p L 1 : ℝ) * (((L 1).length + 1 : ℕ) : ℝ) * m +
        s / (p L 2 : ℝ) * (((L 2).length + 1 : ℕ) : ℝ) * m := by
      calc
        m = 1 * m := by ring
        _ = (s / (p L 0 : ℝ) * (((L 0).length + 1 : ℕ) : ℝ) +
            s / (p L 1 : ℝ) * (((L 1).length + 1 : ℕ) : ℝ) +
            s / (p L 2 : ℝ) * (((L 2).length + 1 : ℕ) : ℝ)) * m := by
              rw [hcoef]
        _ = _ := by ring
    _ ≤ s / (p L 0 : ℝ) * railBound r c (L 0) (L 1) (L 2) +
        s / (p L 1 : ℝ) * railBound r c (L 1) (L 2) (L 0) +
        s / (p L 2 : ℝ) * railBound r c (L 2) (L 0) (L 1) := by
      linarith
    _ = (1 - 1 / pathBase (p L)) * averageBase r c L +
        (1 / pathBase (p L)) * averageJump r c L := by
      change _ = (1 - s) * averageBase r c L + s * averageJump r c L
      let u : Fin 3 → ℝ := fun i ↦ s / (p L i : ℝ)
      have hu (i : Fin 3) : u i * (p L i : ℝ) = s := by
        unfold u
        exact div_mul_cancel₀ s (ne_of_gt (hp i))
      have husum : u 0 + u 1 + u 2 = (1 - 3 * s) / 2 := by
        unfold pathBase at hbase
        rw [Fin.sum_univ_three] at hbase
        unfold u
        ring_nf at hbase ⊢
        linarith
      change u 0 * railBound r c (L 0) (L 1) (L 2) +
          u 1 * railBound r c (L 1) (L 2) (L 0) +
          u 2 * railBound r c (L 2) (L 0) (L 1) = _
      unfold railBound averageBase averageJump
      rw [hlen 0, hlen 1, hlen 2, hstep 0, hstep 1, hstep 2]
      simp only [hc]
      unfold N P
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      ring_nf
      have absorb (i : Fin 3) (a : ℝ) : a * u i * (p L i : ℝ) = a * s := by
        rw [mul_assoc, hu i]
      simp only [absorb 0, absorb 1, absorb 2, hu 0, hu 1, hu 2]
      have hu₂ : u 2 = (1 - 3 * s) / 2 - u 0 - u 1 := by linarith
      rw [hu₂]
      simp only [hc]
      ring

#print axioms connector_sum_default
#print axioms rail_average

end

end RailMixture
