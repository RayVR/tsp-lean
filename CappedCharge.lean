import StretchRails

/-!
This file gives a bound for each unit edge on a three-rail graph with two endpoint triangles.
-/

namespace CappedRails

/-- Unit edges follow a lane or touch one of the two ends. -/
theorem unit_dist_nat {V : Type} [DecidableEq V] {h : ℕ}
    {l : V → Fin 3} {p : V → ℕ} {u v : V}
    (h1 : StretchRails.graphDist h l p u v = 1) :
    (l u = l v ∧ Nat.dist (p u) (p v) ≤ 1) ∨
      p u + p v ≤ 1 ∨ 2 * h ≤ p u + p v + 1 := by
  have hne : u ≠ v := by
    intro huv
    subst huv
    simp [StretchRails.graphDist] at h1
  have hle : ThetaMetric.dist h l p u v ≤ 1 := by
    simp only [StretchRails.graphDist, hne, ↓reduceIte] at h1
    exact (le_max_right 1 _).trans_eq h1
  by_cases hlv : l u = l v
  · left
    rw [ThetaMetric.dist_same h l p hlv] at hle
    exact ⟨hlv, by exact_mod_cast hle⟩
  · right
    rw [ThetaMetric.dist_cross h l p hlv, min_le_iff] at hle
    rcases hle with hle | hle
    · left
      exact_mod_cast hle
    · right
      have hr : ((2 * h : ℕ) : ℝ) ≤ ((p u + p v + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hr

private theorem cost_le_add {V : Type} (h L : ℕ)
    (g : V → Fin 3 × Fin (h + 2 * L + 1)) (u v : V) :
    ThetaMetric.dist (h + 2 * L) Prod.fst (fun x => x.2.val) (g u) (g v) +
        (if (g u).1 = (g v).1 then 0 else 1 : ℝ) ≤
      (((g u).2.val + (g v).2.val + 1 : ℕ) : ℝ) := by
  by_cases hlane : (g u).1 = (g v).1
  · rw [ThetaMetric.dist_same (h + 2 * L) Prod.fst (fun x => x.2.val) hlane,
      if_pos hlane, add_zero]
    have hn : Nat.dist (g u).2.val (g v).2.val ≤ (g u).2.val + (g v).2.val + 1 := by
      unfold Nat.dist
      omega
    exact_mod_cast hn
  · rw [ThetaMetric.dist_cross (h + 2 * L) Prod.fst (fun x => x.2.val) hlane,
      if_neg hlane]
    have hmin := min_le_left (((g u).2.val : ℝ) + (g v).2.val)
      (2 * ((h + 2 * L : ℕ) : ℝ) - (g u).2.val - (g v).2.val)
    have hcast : (((g u).2.val + (g v).2.val + 1 : ℕ) : ℝ) =
        ((g u).2.val : ℝ) + (g v).2.val + 1 := by
      push_cast
      ring
    rw [hcast]
    linarith

private theorem cost_le_sub {V : Type} (h L : ℕ)
    (g : V → Fin 3 × Fin (h + 2 * L + 1)) (u v : V) :
    ThetaMetric.dist (h + 2 * L) Prod.fst (fun x => x.2.val) (g u) (g v) +
        (if (g u).1 = (g v).1 then 0 else 1 : ℝ) ≤
      ((2 * (h + 2 * L) - (g u).2.val - (g v).2.val + 1 : ℕ) : ℝ) := by
  have ha : (g u).2.val ≤ h + 2 * L := Nat.lt_succ_iff.mp (g u).2.isLt
  have hb : (g v).2.val ≤ h + 2 * L := Nat.lt_succ_iff.mp (g v).2.isLt
  by_cases hlane : (g u).1 = (g v).1
  · rw [ThetaMetric.dist_same (h + 2 * L) Prod.fst (fun x => x.2.val) hlane,
      if_pos hlane, add_zero]
    have hn : Nat.dist (g u).2.val (g v).2.val ≤
        2 * (h + 2 * L) - (g u).2.val - (g v).2.val + 1 := by
      unfold Nat.dist
      omega
    exact_mod_cast hn
  · rw [ThetaMetric.dist_cross (h + 2 * L) Prod.fst (fun x => x.2.val) hlane,
      if_neg hlane]
    have hmin := min_le_right (((g u).2.val : ℝ) + (g v).2.val)
      (2 * ((h + 2 * L : ℕ) : ℝ) - (g u).2.val - (g v).2.val)
    have hcast : ((2 * (h + 2 * L) - (g u).2.val - (g v).2.val + 1 : ℕ) : ℝ) =
        2 * ((h + 2 * L : ℕ) : ℝ) - (g u).2.val - (g v).2.val + 1 := by
      have h1 : (g u).2.val ≤ 2 * (h + 2 * L) := by omega
      have h2 : (g v).2.val ≤ 2 * (h + 2 * L) - (g u).2.val := by omega
      rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_sub h1]
      push_cast
      ring
    rw [hcast]
    linarith

/-- Each unit edge obeys the cost bound with endpoint charges. -/
theorem charge {V : Type} [DecidableEq V] (h L : ℕ) (hh : 3 ≤ h)
    (l : V → Fin 3) (p : V → ℕ) (hp : ∀ v, p v ≤ h)
    (g : V → Fin 3 × Fin (h + 2 * L + 1))
    (hleft : ∀ v, p v = 0 → (g v).2.val ≤ L)
    (hright : ∀ v, p v = h → h + L ≤ (g v).2.val)
    (hint : ∀ v, 0 < p v → p v < h → (g v).1 = l v ∧ (g v).2.val = p v + L)
    (u v : V) :
    StretchRails.graphDist h l p u v = 1 →
      ThetaMetric.dist (h + 2 * L) Prod.fst (fun x => x.2.val) (g u) (g v) +
          (if (g u).1 = (g v).1 then 0 else 1 : ℝ) ≤
        1 + (if p u = 0 ∨ p u = h then 2 * (L : ℝ) + 1 else 0) +
          (if p v = 0 ∨ p v = h then 2 * (L : ℝ) + 1 else 0) := by
  intro h1
  have hnat := unit_dist_nat h1
  have hpu : p u ≤ h := hp u
  have hpv : p v ≤ h := hp v
  have hφ_nonneg : ∀ x, 0 ≤ (if p x = 0 ∨ p x = h then 2 * (L : ℝ) + 1 else 0) := by
    intro x
    split_ifs <;> positivity
  have hbd_rhs : (p u = 0 ∨ p u = h ∨ p v = 0 ∨ p v = h) →
      ((2 * L + 2 : ℕ) : ℝ) ≤
        1 + (if p u = 0 ∨ p u = h then 2 * (L : ℝ) + 1 else 0) +
          (if p v = 0 ∨ p v = h then 2 * (L : ℝ) + 1 else 0) := by
    rintro (hu | hu | hv | hv)
    · have := hφ_nonneg v; simp [hu]; linarith
    · have := hφ_nonneg v; simp [hu]; linarith
    · have := hφ_nonneg u; simp [hv]; linarith
    · have := hφ_nonneg u; simp [hv]; linarith
  by_cases hu0 : p u = 0
  · have hgu : (g u).2.val ≤ L := hleft u hu0
    have hnot : p v ≠ h := by
      intro hvh
      rcases hnat with ⟨_, hd⟩ | hsum | hsum
      · unfold Nat.dist at hd; omega
      · omega
      · omega
    have hgv : (g v).2.val ≤ L + 1 := by
      by_cases hv0 : p v = 0
      · have := hleft v hv0; omega
      · have hv_pos : 0 < p v := by omega
        have hv_lt : p v < h := by omega
        have hgv_eq := (hint v hv_pos hv_lt).2
        rcases hnat with ⟨_, hd⟩ | hsum | hsum
        · unfold Nat.dist at hd; omega
        · omega
        · omega
    have hle : (g u).2.val + (g v).2.val + 1 ≤ 2 * L + 2 := by omega
    exact (cost_le_add h L g u v).trans
      ((by exact_mod_cast hle :
          (((g u).2.val + (g v).2.val + 1 : ℕ) : ℝ) ≤ ((2 * L + 2 : ℕ) : ℝ)).trans
        (hbd_rhs (Or.inl hu0)))
  · by_cases huh : p u = h
    · have hgu : h + L ≤ (g u).2.val := hright u huh
      have hnot : p v ≠ 0 := by
        intro hv0
        rcases hnat with ⟨_, hd⟩ | hsum | hsum
        · unfold Nat.dist at hd; omega
        · omega
        · omega
      have hgv : h + L - 1 ≤ (g v).2.val := by
        by_cases hvh : p v = h
        · have := hright v hvh; omega
        · have hv_pos : 0 < p v := by omega
          have hv_lt : p v < h := by omega
          have hgv_eq := (hint v hv_pos hv_lt).2
          rcases hnat with ⟨_, hd⟩ | hsum | hsum
          · unfold Nat.dist at hd; omega
          · omega
          · omega
      have hle : 2 * (h + 2 * L) - (g u).2.val - (g v).2.val + 1 ≤ 2 * L + 2 := by omega
      exact (cost_le_sub h L g u v).trans
        ((by exact_mod_cast hle :
            ((2 * (h + 2 * L) - (g u).2.val - (g v).2.val + 1 : ℕ) : ℝ) ≤
              ((2 * L + 2 : ℕ) : ℝ)).trans
          (hbd_rhs (Or.inr (Or.inl huh))))
    · have hu_pos : 0 < p u := by omega
      have hu_lt : p u < h := by omega
      have hgu := hint u hu_pos hu_lt
      by_cases hv0 : p v = 0
      · have hgv : (g v).2.val ≤ L := hleft v hv0
        have hpu1 : p u = 1 := by
          rcases hnat with ⟨_, hd⟩ | hsum | hsum
          · unfold Nat.dist at hd; omega
          · omega
          · omega
        have hle : (g u).2.val + (g v).2.val + 1 ≤ 2 * L + 2 := by omega
        exact (cost_le_add h L g u v).trans
          ((by exact_mod_cast hle :
              (((g u).2.val + (g v).2.val + 1 : ℕ) : ℝ) ≤ ((2 * L + 2 : ℕ) : ℝ)).trans
            (hbd_rhs (Or.inr (Or.inr (Or.inl hv0)))))
      · by_cases hvh : p v = h
        · have hgv : h + L ≤ (g v).2.val := hright v hvh
          have hpuh : p u = h - 1 := by
            rcases hnat with ⟨_, hd⟩ | hsum | hsum
            · unfold Nat.dist at hd; omega
            · omega
            · omega
          have hle : 2 * (h + 2 * L) - (g u).2.val - (g v).2.val + 1 ≤ 2 * L + 2 := by omega
          exact (cost_le_sub h L g u v).trans
            ((by exact_mod_cast hle :
                ((2 * (h + 2 * L) - (g u).2.val - (g v).2.val + 1 : ℕ) : ℝ) ≤
                  ((2 * L + 2 : ℕ) : ℝ)).trans
              (hbd_rhs (Or.inr (Or.inr (Or.inr hvh)))))
        · have hv_pos : 0 < p v := by omega
          have hv_lt : p v < h := by omega
          have hgv := hint v hv_pos hv_lt
          have hsame : l u = l v ∧ Nat.dist (p u) (p v) ≤ 1 := by
            rcases hnat with hsame | hsum | hsum
            · exact hsame
            · omega
            · omega
          have hglane : (g u).1 = (g v).1 := by rw [hgu.1, hgv.1, hsame.1]
          rw [ThetaMetric.dist_same (h + 2 * L) Prod.fst (fun x => x.2.val) hglane,
            if_pos hglane, add_zero]
          have hdist : Nat.dist (g u).2.val (g v).2.val ≤ 1 := by
            rw [hgu.2, hgv.2]
            have hd := hsame.2
            unfold Nat.dist at hd ⊢
            omega
          have h1le : (Nat.dist (g u).2.val (g v).2.val : ℝ) ≤ 1 := by exact_mod_cast hdist
          have hφu := hφ_nonneg u
          have hφv := hφ_nonneg v
          linarith

#print axioms charge

end CappedRails
