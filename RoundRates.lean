import LinearGaps

/-!
Arithmetic bounds give linear Sherali-Adams levels and square-root sum-of-squares levels
for all large vertex counts.
The same inequalities apply to the tour and path bounds in `LinearGaps`.
-/

namespace RoundRates

/-- The sum-of-squares threshold has the upper bound `57600 * d ^ 2` when `1 ≤ d`. -/
theorem sos_threshold_le {d : ℕ} (hd : 1 ≤ d) :
    4 * (97 * d + 22) ^ 2 + 5 * (97 * d + 22) ≤ 57600 * d ^ 2 := by
  have h : 4 * (97 * d + 22) ^ 2 + 5 * (97 * d + 22) =
      37636 * d ^ 2 + 17557 * d + 2046 := by ring
  have hd2 : d ≤ d ^ 2 := by simpa [sq] using Nat.le_mul_self d
  have h1 : 1 ≤ d ^ 2 := hd.trans hd2
  omega

/-- The error bound gives a tour lower bound from the cycle inequality of `LinearGaps.cycle`. -/
theorem cycle_lower {n t : ℕ} {ε b : ℝ} (hε : 0 < ε)
    (hb : 4 * (n : ℝ) - (44 * (t : ℝ) + 62) ≤ 3 * b)
    (herr : 44 * (t : ℝ) + 62 < ε * ((n : ℝ) - 1)) :
    (4 / 3 - ε / 3) * (n : ℝ) < b := by
  linarith

/-- The error bound gives a path lower bound from the path inequality of `LinearGaps.path`. -/
theorem path_lower {n t : ℕ} {ε b : ℝ}
    (hb : 3 * ((n : ℝ) - 1) - (44 * (t : ℝ) + 58) ≤ 2 * b)
    (herr : 44 * (t : ℝ) + 62 < ε * ((n : ℝ) - 1)) :
    (3 / 2 - ε / 2) * ((n : ℝ) - 1) < b := by
  linarith

/-- For each positive error bound, all large vertex counts have joint Sherali-Adams and
sum-of-squares levels. -/
theorem exists_levels (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ t d : ℕ,
        44 * t + 64 ≤ n ∧
        1 ≤ d ∧
        4 * (97 * d + 22) ^ 2 + 5 * (97 * d + 22) ≤ t ∧
        δ * (n : ℝ) ≤ t ∧
        δ * (n : ℝ) ≤ (d : ℝ) ^ 2 ∧
        (44 * (t : ℝ) + 62) < ε * ((n : ℝ) - 1) := by
  let η : ℝ := min ε 1
  have hη_pos : 0 < η := lt_min hε zero_lt_one
  have hη_one : η ≤ 1 := min_le_right ε 1
  have hη_le : η ≤ ε := min_le_left ε 1
  obtain ⟨m, hm⟩ := exists_nat_gt (88 / η)
  let M : ℕ := m + 45
  have hM45 : 45 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  have hM_real_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have h88 : 88 < η * (M : ℝ) := by
    have hmM : (m : ℝ) < M := by exact_mod_cast (show m < M by omega)
    have hdiv : 88 / η < M := hm.trans hmM
    have hmul := (div_lt_iff₀ hη_pos).mp hdiv
    linarith only [hmul]
  refine ⟨1 / (921600 * (M : ℝ)), by positivity, 57600 * M, ?_⟩
  intro n hn
  let t : ℕ := n / M
  let q : ℕ := t / 57600
  let d : ℕ := Nat.sqrt q
  have ht57600 : 57600 ≤ t := (Nat.le_div_iff_mul_le hM_pos).mpr hn
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by decide : 0 < 57600)).mpr (by omega)
  have hd_lt : q < (d + 1) * (d + 1) := Nat.lt_succ_sqrt q
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hd_lt
    omega
  have hMt : M * t ≤ n := Nat.mul_div_le n M
  have h45t : 45 * t ≤ M * t := Nat.mul_le_mul_right t hM45
  have h44 : 44 * t + 64 ≤ n := by omega
  have hd2_le_q : d ^ 2 ≤ q := by
    simpa [sq] using Nat.sqrt_le q
  have hq_le_t : 57600 * q ≤ t := Nat.mul_div_le t 57600
  have hsos : 4 * (97 * d + 22) ^ 2 + 5 * (97 * d + 22) ≤ t := by
    calc
      4 * (97 * d + 22) ^ 2 + 5 * (97 * d + 22) ≤ 57600 * d ^ 2 := sos_threshold_le hd1
      _ ≤ 57600 * q := Nat.mul_le_mul_left 57600 hd2_le_q
      _ ≤ t := hq_le_t
  have hn_le_2Mt : n ≤ 2 * M * t := by
    have hmod : n % M < M := Nat.mod_lt n hM_pos
    have hdiv : M * t + n % M = n := Nat.div_add_mod n M
    have hM_le_Mt : M ≤ M * t := Nat.le_mul_of_pos_right M (by omega)
    have h2Mt : 2 * M * t = M * t + M * t := by ring
    omega
  have ht_le_q : t ≤ 115200 * q := by
    have hmod : t % 57600 < 57600 := Nat.mod_lt t (by decide : 0 < 57600)
    have hdiv : 57600 * q + t % 57600 = t := Nat.div_add_mod t 57600
    omega
  have hq_le_4d2 : q ≤ 4 * d ^ 2 := by
    have h2 : d + 1 ≤ 2 * d := by omega
    have hsq : (d + 1) * (d + 1) ≤ (2 * d) * (2 * d) := Nat.mul_le_mul h2 h2
    have h4 : (2 * d) * (2 * d) = 4 * d ^ 2 := by ring
    omega
  have hn_le_t_nat : n ≤ 921600 * M * t := by
    calc
      n ≤ 2 * M * t := hn_le_2Mt
      _ ≤ 921600 * M * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_right M (by decide))
  have hn_le_d2_nat : n ≤ 921600 * M * d ^ 2 := by
    calc
      n ≤ 2 * M * t := hn_le_2Mt
      _ ≤ 2 * M * (115200 * q) := Nat.mul_le_mul_left (2 * M) ht_le_q
      _ ≤ 2 * M * (115200 * (4 * d ^ 2)) :=
        Nat.mul_le_mul_left (2 * M) (Nat.mul_le_mul_left 115200 hq_le_4d2)
      _ = 921600 * M * d ^ 2 := by ring
  have hn_le_t : (n : ℝ) ≤ 921600 * (M : ℝ) * (t : ℝ) := by exact_mod_cast hn_le_t_nat
  have hn_le_d2 : (n : ℝ) ≤ 921600 * (M : ℝ) * (d : ℝ) ^ 2 := by exact_mod_cast hn_le_d2_nat
  have hden : (0 : ℝ) < 921600 * (M : ℝ) := by positivity
  have hδt : 1 / (921600 * (M : ℝ)) * (n : ℝ) ≤ (t : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith only [hn_le_t]
  have hδd : 1 / (921600 * (M : ℝ)) * (n : ℝ) ≤ (d : ℝ) ^ 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith only [hn_le_d2]
  have herr : 44 * (t : ℝ) + 62 < ε * ((n : ℝ) - 1) := by
    have hMtR : (M : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMt
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith only [htR]
    have h1 : 88 * (t : ℝ) < η * ((M : ℝ) * (t : ℝ)) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right h88 ht_pos
    have h2 : η * ((M : ℝ) * (t : ℝ)) ≤ η * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hMtR hη_pos.le
    have hε_err : η * ((n : ℝ) - 1) ≤ ε * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hη_le (by linarith only [hn1R])
    linarith only [h1, h2, htR, hη_one, hε_err]
  exact ⟨t, d, h44, hd1, hsos, hδt, hδd, herr⟩

#print axioms sos_threshold_le
#print axioms cycle_lower
#print axioms path_lower
#print axioms exists_levels

open TSPRealTours StandardSA

/-- For each large size and each problem, one graph gives the two hierarchy bounds.
The graph distances have unit edge lengths.
The same optimum applies to a Hamiltonian solution and a walk that visits all vertices. -/
theorem simultaneous (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ (G : SimpleGraph (Fin n)) (b : ℝ),
        let c := GraphicTour.distance G
        G.Connected ∧
        (∀ t : ℕ, (t : ℝ) ≤ δ*n →
          IsLeast {v : ℝ | ∃ y, Feasible t y ∧ objective c (projection y) = v} (n:ℝ)) ∧
        (∀ r : ℕ, 1 ≤ r → (r:ℝ)^2 ≤ δ*n →
          IsLeast {v : ℝ | ∃ y, StandardSOS.Feasible r y ∧ objective c (projection y) = v} (n:ℝ)) ∧
        IsLeast {v : ℝ | ∃ a l, IsTour a l ∧ pathCost c a l a = v} b ∧
        IsLeast {v : ℝ | ∃ (a : Fin n) (w : G.Walk a a),
          (∀ x, x ∈ w.support) ∧ (w.length : ℝ) = v} b ∧
        (4/3 - ε) * (n:ℝ) < b ∧ b < 4/3 * (n:ℝ)) ∧
      (∃ (G : SimpleGraph (Fin n)) (e : Edge (Fin n)) (b : ℝ),
        let c := GraphicTour.distance G
        G.Connected ∧
        (∀ t : ℕ, (t:ℝ) ≤ δ*n →
          IsLeast {v : ℝ | ∃ y, PathSystems.SA e t y ∧ objective c (projection y) = v} (n-1:ℝ)) ∧
        (∀ r : ℕ, 1 ≤ r → (r:ℝ)^2 ≤ δ*n →
          IsLeast {v : ℝ | ∃ y, PathSystems.SOS e r y ∧ objective c (projection y) = v} (n-1:ℝ)) ∧
        IsLeast {v : ℝ | ∃ l, (e.1.1 :: (l ++ [e.1.2])).Nodup ∧
          (∀ x, x ∈ e.1.1 :: (l ++ [e.1.2])) ∧ pathCost c e.1.1 l e.1.2 = v} b ∧
        IsLeast {v : ℝ | ∃ w : G.Walk e.1.1 e.1.2, (∀ x, x ∈ w.support) ∧ (w.length : ℝ) = v} b ∧
        (3/2 - ε) * ((n:ℝ)-1) < b ∧ b < 3/2 * ((n:ℝ)-1)) := by
  have hε' : 0 < 2*ε := by positivity
  obtain ⟨δ,hδ,N,hN⟩ := exists_levels _ hε'
  refine ⟨δ,hδ,N,?_⟩
  intro n hn
  obtain ⟨t,d,hn₀,hd,hdt,ht,h₂,herr⟩ := hN n hn
  have hlin (s : ℕ) (hs : (s:ℝ) ≤ δ*n) : s ≤ t := by exact_mod_cast hs.trans ht
  have hroot (r : ℕ) (hr : (r:ℝ)^2 ≤ δ*n) : r ≤ d+1 := by
    have h : r^2 ≤ d^2 := by exact_mod_cast hr.trans h₂
    nlinarith
  constructor
  · obtain ⟨G,b,hg,ha,hq,hb,hw,hl,hu⟩ := LinearGaps.cycle n t hn₀
    refine ⟨G,b,hg,(fun s hs => ha s (hlin s hs)),
      (fun r h hr => hq d hd hdt r h (hroot r hr)),hb,hw,?_,by linarith⟩
    have he := mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)
    linarith only [cycle_lower hε' hl herr,he]
  · obtain ⟨G,e,b,hg,ha,hq,hb,hw,hl,hu⟩ := LinearGaps.path n t hn₀
    refine ⟨G,e,b,hg,(fun s hs => ha s (hlin s hs)),
      (fun r h hr => hq d hd hdt r h (hroot r hr)),hb,hw,?_,by linarith⟩
    linarith only [path_lower hl herr]

#print axioms simultaneous

end RoundRates
