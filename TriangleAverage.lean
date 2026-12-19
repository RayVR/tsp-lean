import SidePrice

/-!
# Three-block average from two side price bounds

This file gives a finite average lemma for three state laws `A`, `B`, and `C`.
Cross tables `X`, `Y`, and `Z` each have total weight `1`.
Row sums match `expectedEndpoint` on `A` and `B`, and column sums of `X` and `Z` match `z₀` and `z₁` on `C`.
Two calls to `side_price` and column minima on `C` yield the global `4 / 3` bound on `L`.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

/-- Describe one of the two dual price choices from `side_price` at a vertex `u`. -/
def SideOption {A B C I : Type}
    (p P : I → ℝ) (a b : I → A)
    (cX : A → C → ℝ) (cY : A → B → ℝ)
    (m d : ℝ) (u : A) (φ : ℝ) : Prop :=
  ∃ i w, 0 < p i ∧
    ((u = a i ∧ w = b i) ∨ (u = b i ∧ w = a i)) ∧
    ((∃ v : B, 2 * P i + cY w v ≤ φ) ∨
      (∃ t : C, ∀ t₀ : C, P i + m + d + cX w t - cX u t₀ ≤ φ))

private theorem col_min_bound {U C : Type}
    [Fintype U] [Fintype C]
    (X c : U → C → ℝ) (φ : U → ℝ)
    (hX0 : ∀ u t, 0 ≤ X u t) :
    ∃ α : C → ℝ,
      (∀ t, 0 < ∑ u : U, X u t →
        ∃ u : U, 0 < X u t ∧ α t = 4 * c u t + 2 * φ u) ∧
      (∑ t : C, (∑ u : U, X u t) * α t) ≤
        4 * (∑ u : U, ∑ t : C, X u t * c u t) +
        2 * (∑ u : U, (∑ t : C, X u t) * φ u) := by
  classical
  let supp : C → Finset U := fun t => univ.filter fun u => 0 < X u t
  let val : U → C → ℝ := fun u t => 4 * c u t + 2 * φ u
  have hα_ex : ∀ t : C,
      ∃ r : ℝ,
        (∀ u ∈ supp t, r ≤ val u t) ∧
        ((supp t).Nonempty → ∃ u ∈ supp t, r = val u t) := by
    intro t
    by_cases hne : (supp t).Nonempty
    · obtain ⟨u₀, hu₀, hmin⟩ := exists_min_image (supp t) (fun u => val u t) hne
      exact ⟨val u₀ t, hmin, fun _ => ⟨u₀, hu₀, rfl⟩⟩
    · refine ⟨0, ?_, fun h => (hne h).elim⟩
      intro u hu
      exact (hne ⟨u, hu⟩).elim
  choose α hα_le hα_eq using hα_ex
  have hsupp_ne (t : C) (hpos : 0 < ∑ u : U, X u t) : (supp t).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hzero : (∑ u : U, X u t) = 0 := by
      refine sum_eq_zero fun u _ => ?_
      have hnot : ¬ 0 < X u t := by
        intro hp
        have hmem : u ∈ supp t := mem_filter.mpr ⟨mem_univ u, hp⟩
        simp [h] at hmem
      exact le_antisymm (not_lt.mp hnot) (hX0 u t)
    linarith
  have hcol_le (t : C) :
      (∑ u : U, X u t) * α t ≤ ∑ u : U, X u t * val u t := by
    rw [sum_mul]
    refine sum_le_sum fun u _ => ?_
    rcases eq_or_lt_of_le (hX0 u t) with hXz | hXp
    · simp [← hXz]
    · have hmem : u ∈ supp t := mem_filter.mpr ⟨mem_univ u, hXp⟩
      exact mul_le_mul_of_nonneg_left (hα_le t u hmem) (hX0 u t)
  refine ⟨α, ?_, ?_⟩
  · intro t hpos
    obtain ⟨u, hu, hαu⟩ := hα_eq t (hsupp_ne t hpos)
    exact ⟨u, (mem_filter.mp hu).2, hαu⟩
  · calc
      (∑ t : C, (∑ u : U, X u t) * α t)
          ≤ ∑ t : C, ∑ u : U, X u t * (4 * c u t + 2 * φ u) :=
            sum_le_sum fun t _ => hcol_le t
      _ = ∑ u : U, ∑ t : C, (4 * (X u t * c u t) + 2 * (X u t * φ u)) := by
            rw [sum_comm]
            refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => by ring
      _ = 4 * (∑ u : U, ∑ t : C, X u t * c u t) +
          2 * (∑ u : U, (∑ t : C, X u t) * φ u) := by
            simp_rw [sum_add_distrib, ← mul_sum, ← sum_mul]

private theorem sum_col_mul {C K : Type} [Fintype C] [DecidableEq C] [Fintype K]
    (s : K → ℝ) (z : K → C) (w : C → ℝ) :
    (∑ t : C, (∑ k : K, if z k = t then s k else 0) * w t) =
      ∑ k : K, s k * w (z k) := by
  calc
    (∑ t : C, (∑ k : K, if z k = t then s k else 0) * w t)
        = ∑ t : C, ∑ k : K, if z k = t then s k * w t else 0 := by
          refine sum_congr rfl fun t _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
    _ = ∑ k : K, ∑ t : C, if z k = t then s k * w t else 0 := sum_comm
    _ = ∑ k : K, s k * w (z k) := by
          refine sum_congr rfl fun k _ => ?_
          simp

/-- Bound `3 * L` by `4` times the total mean cost of blocks `A`, `B`, and `C` and tables `X`, `Y`, and `Z`.
The theorem applies `side_price` to blocks `A` and `B`, takes column minima on `C`, and sums against `s`. -/
theorem triangle_average {A B C : Type}
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C]
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (p P : I → ℝ) (a₀ a₁ : I → A)
    (q Q : J → ℝ) (b₀ b₁ : J → B)
    (s R : K → ℝ) (z₀ z₁ : K → C)
    (X : A → C → ℝ) (Y : A → B → ℝ) (Z : B → C → ℝ)
    (x : A → C → ℝ) (y : A → B → ℝ) (z : B → C → ℝ)
    (mA mB d L : ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∑ k, s k = 1)
    (hX0 : ∀ u t, 0 ≤ X u t) (hX1 : (∑ u : A, ∑ t : C, X u t) = 1)
    (hY0 : ∀ u v, 0 ≤ Y u v) (hY1 : (∑ u : A, ∑ v : B, Y u v) = 1)
    (hZ0 : ∀ v t, 0 ≤ Z v t) (hZ1 : (∑ v : B, ∑ t : C, Z v t) = 1)
    (hrowA : ∀ u : A, (∑ t : C, X u t) + (∑ v : B, Y u v) = expectedEndpoint p a₀ a₁ u)
    (hrowB : ∀ v : B, (∑ t : C, Z v t) + (∑ u : A, Y u v) = expectedEndpoint q b₀ b₁ v)
    (hcolX : ∀ t : C, (∑ u : A, X u t) = ∑ k : K, if z₀ k = t then s k else 0)
    (hcolZ : ∀ t : C, (∑ v : B, Z v t) = ∑ k : K, if z₁ k = t then s k else 0)
    (hmA : ∀ i, 0 < p i → mA ≤ P i)
    (hmB : ∀ j, 0 < q j → mB ≤ Q j)
    (hd : ∀ u v, d ≤ y u v)
    (hlocal : ∀ k, 0 < s k → ∀ u v φ ψ,
      0 < X u (z₀ k) → 0 < Z v (z₁ k) →
      SideOption p P a₀ a₁ x y mA d u φ →
      SideOption q Q b₀ b₁ z (fun v u => y u v) mB d v ψ →
      3 * L ≤ 4 * R k + 4 * x u (z₀ k) + 4 * z v (z₁ k) + 2 * φ + 2 * ψ) :
    3 * L ≤ 4 * ((∑ i, p i * P i) + (∑ j, q j * Q j) + (∑ k, s k * R k) +
      (∑ u, ∑ t, X u t * x u t) + (∑ u, ∑ v, Y u v * y u v) +
      (∑ v, ∑ t, Z v t * z v t)) := by
  have hY1' : (∑ v : B, ∑ u : A, Y u v) = 1 := by
    rw [sum_comm]
    exact hY1
  obtain ⟨φA, hφA_wit, hφA_sum⟩ :=
    side_price p P a₀ a₁ X Y x y mA d hp0 hp1 hX0 hX1 hY0 hY1 hrowA hmA hd
  obtain ⟨φB, hφB_wit, hφB_sum⟩ :=
    side_price q Q b₀ b₁ Z (fun v u => Y u v) z (fun v u => y u v) mB d
      hq0 hq1 hZ0 hZ1 (fun v u => hY0 u v) hY1' hrowB hmB (fun v u => hd u v)
  have hφB_sum' :
      (∑ v : B, (∑ t : C, Z v t) * φB v) ≤
        2 * (∑ j, q j * Q j) + (∑ u : A, ∑ v : B, Y u v * y u v) := by
    simpa only [sum_comm (s := (univ : Finset B)) (t := (univ : Finset A))] using hφB_sum
  obtain ⟨α, hα_wit, hα_sum⟩ := col_min_bound X x φA hX0
  obtain ⟨β, hβ_wit, hβ_sum⟩ := col_min_bound Z z φB hZ0
  have hpt (k : K) :
      s k * (3 * L) ≤ s k * (4 * R k + α (z₀ k) + β (z₁ k)) := by
    rcases eq_or_lt_of_le (hs0 k) with hsz | hsk
    · simp [← hsz]
    · have hcolX_pos : 0 < ∑ u : A, X u (z₀ k) := by
        rw [hcolX (z₀ k)]
        have hsingle : (if z₀ k = z₀ k then s k else 0) ≤
            ∑ k' : K, if z₀ k' = z₀ k then s k' else 0 :=
          single_le_sum (f := fun k' => if z₀ k' = z₀ k then s k' else 0)
            (fun k' _ => by dsimp only; split_ifs <;> first | exact hs0 k' | exact le_rfl) (mem_univ k)
        simp only [↓reduceIte] at hsingle
        exact lt_of_lt_of_le hsk hsingle
      have hcolZ_pos : 0 < ∑ v : B, Z v (z₁ k) := by
        rw [hcolZ (z₁ k)]
        have hsingle : (if z₁ k = z₁ k then s k else 0) ≤
            ∑ k' : K, if z₁ k' = z₁ k then s k' else 0 :=
          single_le_sum (f := fun k' => if z₁ k' = z₁ k then s k' else 0)
            (fun k' _ => by dsimp only; split_ifs <;> first | exact hs0 k' | exact le_rfl) (mem_univ k)
        simp only [↓reduceIte] at hsingle
        exact lt_of_lt_of_le hsk hsingle
      obtain ⟨u, hXu, hαu⟩ := hα_wit (z₀ k) hcolX_pos
      obtain ⟨v, hZv, hβv⟩ := hβ_wit (z₁ k) hcolZ_pos
      have hrowX_pos : 0 < ∑ t : C, X u t :=
        lt_of_lt_of_le hXu (single_le_sum (fun t _ => hX0 u t) (mem_univ (z₀ k)))
      have hrowZ_pos : 0 < ∑ t : C, Z v t :=
        lt_of_lt_of_le hZv (single_le_sum (fun t _ => hZ0 v t) (mem_univ (z₁ k)))
      have hAopt : SideOption p P a₀ a₁ x y mA d u (φA u) := hφA_wit u hrowX_pos
      have hBopt : SideOption q Q b₀ b₁ z (fun v u => y u v) mB d v (φB v) := hφB_wit v hrowZ_pos
      have h3L := hlocal k hsk u v (φA u) (φB v) hXu hZv hAopt hBopt
      have hle : 3 * L ≤ 4 * R k + α (z₀ k) + β (z₁ k) := by
        rw [hαu, hβv]
        linarith
      exact mul_le_mul_of_nonneg_left hle (hs0 k)
  have hsum_pt :
      (∑ k : K, s k * (3 * L)) ≤ ∑ k : K, s k * (4 * R k + α (z₀ k) + β (z₁ k)) :=
    sum_le_sum fun k _ => hpt k
  have hlhs : (∑ k : K, s k * (3 * L)) = 3 * L := by
    rw [← sum_mul, hs1, one_mul]
  have hα_id : (∑ t : C, (∑ u : A, X u t) * α t) = ∑ k : K, s k * α (z₀ k) := by
    simp_rw [hcolX]
    exact sum_col_mul s z₀ α
  have hβ_id : (∑ t : C, (∑ v : B, Z v t) * β t) = ∑ k : K, s k * β (z₁ k) := by
    simp_rw [hcolZ]
    exact sum_col_mul s z₁ β
  have hrhs :
      (∑ k : K, s k * (4 * R k + α (z₀ k) + β (z₁ k))) =
        4 * (∑ k : K, s k * R k) +
        (∑ t : C, (∑ u : A, X u t) * α t) +
        (∑ t : C, (∑ v : B, Z v t) * β t) := by
    rw [hα_id, hβ_id]
    calc
      (∑ k : K, s k * (4 * R k + α (z₀ k) + β (z₁ k)))
          = ∑ k : K, (4 * (s k * R k) + s k * α (z₀ k) + s k * β (z₁ k)) := by
            refine sum_congr rfl fun k _ => by ring
      _ = 4 * (∑ k : K, s k * R k) +
          (∑ k : K, s k * α (z₀ k)) +
          (∑ k : K, s k * β (z₁ k)) := by
            simp_rw [sum_add_distrib, ← mul_sum]
  linarith [hsum_pt, hlhs, hrhs, hα_sum, hβ_sum, hφA_sum, hφB_sum']

#print axioms triangle_average

end
end RailBridge
