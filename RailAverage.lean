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
  have hj : J ≠ [] := by intro h; simp [h] at hJ
  have hk : K ≠ [] := by intro h; simp [h] at hK
  have lower := rail_tour c hc r m hmin I J K hj hk hn hcover
  apply splice_bound c hc r m hmin I J K hI hj hk hn hcover
    (c (J.headD r) (K.headD r)) (c (J.getLast?.getD r) (K.getLast?.getD r))
  · simpa only [List.take_zero, List.drop_zero, link_nil] using lower 0 (Nat.zero_le _)
  · simpa only [List.take_length, List.drop_length, List.reverse_nil, link_nil] using
      lower I.length (le_refl _)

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

#print axioms rail_average

end

end RailMixture
