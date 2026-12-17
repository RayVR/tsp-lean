import GaugeUltrametricCut

/-!
Gauge shift for rooted hyperbolic dissimilarities.

The rooted four-point inequality gives an approximate ultrametric after a gauge shift.
The argument does not require a triangle inequality on the initial costs.
A supplied ultrametric and a strict margin give exact cut bounds.
-/

namespace HyperbolicGauge
open TSPRealTours SelectedCutTours UltrametricOutsideCut UltrametricUnanchoredCut GaugeUltrametricCut

variable {V : Type*}

/-- Vertex potential for the gauge shift. -/
def potential (d : V → V → ℝ) (r : V) (M : ℝ) (i : V) : ℝ :=
  M - d i r

/-- Zero-diagonal gauge shift of `d` at root `r` with bound `M`. -/
def gauge [DecidableEq V] (d : V → V → ℝ) (r : V) (M : ℝ) (i j : V) : ℝ :=
  if i = j then 0 else d i j + (M - d i r) + (M - d j r)

/-- Tree LCA depth for an ultrametric `U` and a radius bound `M`. -/
noncomputable def lcaDepth (U : V → V → ℝ) (M : ℝ) (i j : V) : ℝ :=
  M - U i j / 2

/-- `gauge` equals `reweightOffDiag` for `potential`. -/
theorem gauge_eq_reweightOffDiag [DecidableEq V] (d : V → V → ℝ) (r : V) (M : ℝ) (i j : V) :
    gauge d r M i j = reweightOffDiag d (potential d r M) i j := rfl

/-- `gauge` has a zero diagonal. -/
theorem gauge_diag [DecidableEq V] (d : V → V → ℝ) (r : V) (M : ℝ) (i : V) :
    gauge d r M i i = 0 := by
  simp [gauge]

/-- `gauge` is nonnegative when `d ≥ 0` and `d i r ≤ M`. -/
theorem gauge_nonneg [DecidableEq V] (d : V → V → ℝ) (r : V) (M : ℝ)
    (hd_nonneg : ∀ i j, 0 ≤ d i j) (hM : ∀ i, d i r ≤ M) (i j : V) :
    0 ≤ gauge d r M i j := by
  by_cases hij : i = j
  · simp [gauge, hij]
  · simp only [gauge, if_neg hij]
    linarith only [hd_nonneg i j, hM i, hM j]

/-- `gauge` is symmetric when `d` is symmetric. -/
theorem gauge_symm [DecidableEq V] (d : V → V → ℝ) (r : V) (M : ℝ)
    (hd_symm : ∀ i j, d i j = d j i) (i j : V) :
    gauge d r M i j = gauge d r M j i := by
  by_cases hij : i = j
  · simp [gauge, hij]
  · simp only [gauge, if_neg hij, if_neg (Ne.symm hij)]
    rw [hd_symm i j]
    ring

/-- The rooted four-point inequality gives the `2 * δ` ultrametric bound for `gauge`. -/
theorem gauge_approx_ultrametric [DecidableEq V] (d : V → V → ℝ) (r : V) (M δ : ℝ)
    (hd_nonneg : ∀ i j, 0 ≤ d i j) (hM : ∀ i, d i r ≤ M) (hδ : 0 ≤ δ)
    (hhyp : ∀ i j k, d i k + d j r ≤ max (d i j + d k r) (d j k + d i r) + 2 * δ)
    (i j k : V) :
    gauge d r M i k ≤ max (gauge d r M i j) (gauge d r M j k) + 2 * δ := by
  by_cases hik : i = k
  · rw [hik, gauge_diag]
    have hnonneg : 0 ≤ gauge d r M k j := gauge_nonneg d r M hd_nonneg hM k j
    exact le_trans hnonneg (le_trans (le_max_left _ _) (by linarith only [hδ]))
  · by_cases hij : i = j
    · subst j
      exact le_trans (le_max_right _ _) (by linarith only [hδ])
    · by_cases hjk : j = k
      · subst k
        exact le_trans (le_max_left _ _) (by linarith only [hδ])
      · simp only [gauge, if_neg hik, if_neg hij, if_neg hjk]
        have h := hhyp i j k
        rcases le_total (d i j + d k r) (d j k + d i r) with hle | hle
        · rw [max_eq_right hle] at h
          exact le_trans (by linarith only [h])
            (add_le_add_right (le_max_right _ _) (2 * δ))
        · rw [max_eq_left hle] at h
          exact le_trans (by linarith only [h])
            (add_le_add_right (le_max_left _ _) (2 * δ))

/-- Combined properties of `gauge` from rooted four-point `δ`-hyperbolicity. -/
theorem gauge_properties [DecidableEq V] (d : V → V → ℝ) (r : V) (M δ : ℝ)
    (hd_nonneg : ∀ i j, 0 ≤ d i j) (hd_symm : ∀ i j, d i j = d j i)
    (hM : ∀ i, d i r ≤ M) (hδ : 0 ≤ δ)
    (hhyp : ∀ i j k, d i k + d j r ≤ max (d i j + d k r) (d j k + d i r) + 2 * δ) :
    (∀ i j, 0 ≤ gauge d r M i j) ∧
    (∀ i j, gauge d r M i j = gauge d r M j i) ∧
    (∀ i, gauge d r M i i = 0) ∧
    (∀ i j k, gauge d r M i k ≤ max (gauge d r M i j) (gauge d r M j k) + 2 * δ) :=
  ⟨gauge_nonneg d r M hd_nonneg hM,
    gauge_symm d r M hd_symm,
    gauge_diag d r M,
    gauge_approx_ultrametric d r M δ hd_nonneg hM hδ hhyp⟩

/-- Off-diagonal gauge interval for `d` from `U ≤ gauge ≤ U + η`. -/
theorem offDiag_gauge_interval [DecidableEq V] (d U : V → V → ℝ) (r : V) (M η : ℝ)
    (happrox : ∀ i j, U i j ≤ gauge d r M i j ∧ gauge d r M i j ≤ U i j + η)
    {i j : V} (hij : i ≠ j) :
    d i j ∈ Set.Icc (U i j - (M - d i r) - (M - d j r))
      (U i j - (M - d i r) - (M - d j r) + η) := by
  obtain ⟨hlo, hhi⟩ := happrox i j
  simp only [gauge, if_neg hij] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Off-diagonal tree-gauge interval for `d` from `U ≤ gauge ≤ U + η`. -/
theorem offDiag_tree_gauge_interval [DecidableEq V] (d U : V → V → ℝ) (r : V) (M η : ℝ)
    (happrox : ∀ i j, U i j ≤ gauge d r M i j ∧ gauge d r M i j ≤ U i j + η)
    {i j : V} (hij : i ≠ j) :
    d i r + d j r - 2 * lcaDepth U M i j ≤ d i j ∧
    d i j ≤ d i r + d j r - 2 * lcaDepth U M i j + η := by
  obtain ⟨hlo, hhi⟩ := offDiag_gauge_interval d U r M η happrox hij
  simp only [lcaDepth]
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private theorem lcaDepth_strongTriangle (U : V → V → ℝ) (M : ℝ)
    (hU_tri : StrongTriangle U) (i j k : V) :
    min (lcaDepth U M i j) (lcaDepth U M j k) ≤ lcaDepth U M i k := by
  have h := hU_tri i j k
  simp only [lcaDepth]
  rcases le_total (U i j) (U j k) with hle | hle
  · rw [max_eq_right hle] at h
    exact le_trans (min_le_right _ _) (by linarith only [h])
  · rw [max_eq_left hle] at h
    exact le_trans (min_le_left _ _) (by linarith only [h])

/-- Exact cut bounds from a gauge interval on distinct pairs. -/
theorem every_optimum_all_cuts_of_offDiag_interval (d U : V → V → ℝ) (r₀ : V) (M η : ℝ)
    (hd_symm : ∀ i j, d i j = d j i)
    (hd_diag : ∀ i, d i i = 0)
    (hM : ∀ i, d i r₀ ≤ M)
    (hU_tri : StrongTriangle U)
    (hU_symm : ∀ i j, U i j = U j i)
    (hU_diag : ∀ i, U i i ≤ 0)
    (hinterval : ∀ i j, i ≠ j →
      d i j ∈ Set.Icc (U i j - (M - d i r₀) - (M - d j r₀))
        (U i j - (M - d i r₀) - (M - d j r₀) + η))
    (cuts : (V → Bool) → Prop) (rTour : V) (tour : List V) (ht : IsTour rTour tour)
    (cert : ∀ s, cuts s → (∃ v, s v = false) ∧ (∃ v, s v = true) ∧
      ∃ hIn hOut : ℝ, hIn + 2 * η < hOut ∧
        (∀ i j, s i = true → s j = true → U i j ≤ hIn) ∧
        (∀ i j, s i = false → s j = true → hOut ≤ U i j))
    (opt : ∀ l, IsTour rTour l → pathCost d rTour tour rTour ≤ pathCost d rTour l rTour) :
    ∀ s, cuts s → crossing s rTour tour rTour = 2 := by
  refine gauge_every_optimum_all_cuts d U (potential d r₀ M)
    hd_symm hU_tri hU_symm ?_ cuts rTour tour ht ?_ opt
  · intro i j
    by_cases hij : i = j
    · subst j
      simp only [reweight, potential]
      linarith only [hU_diag i, hd_diag i, hM i]
    · have hlo := (hinterval i j hij).1
      simp only [reweight, potential]
      linarith only [hlo]
  · intro s hs
    obtain ⟨hnf, hnt, hIn, hOut, hgap, hInU, hOutU⟩ := cert s hs
    obtain ⟨v₀, hv₀⟩ := hnf
    obtain ⟨v₁, hv₁⟩ := hnt
    have h01 : v₀ ≠ v₁ := by
      intro heq
      rw [heq, hv₁] at hv₀
      simp at hv₀
    have hη : 0 ≤ η := by
      obtain ⟨hlo, hhi⟩ := hinterval v₀ v₁ h01
      linarith only [hlo, hhi]
    refine ⟨⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, hOut, hIn + η, η, by linarith only [hgap], ?_, hOutU, ?_, ?_⟩
    · intro i j hi hj
      linarith only [hInU i j hi hj, hgap, hη]
    · intro i j hi hj hij
      have hhi := (hinterval i j hij).2
      simp only [reweight, potential]
      linarith only [hhi, hInU i j hi hj]
    · intro i j _ _ hij
      have hhi := (hinterval i j hij).2
      simp only [reweight, potential]
      linarith only [hhi]

/-- The interval `U ≤ gauge ≤ U + η` gives exact cut bounds for `d`. -/
theorem every_optimum_all_cuts [DecidableEq V] (d U : V → V → ℝ) (r₀ : V) (M η : ℝ)
    (hd_symm : ∀ i j, d i j = d j i)
    (hU_tri : StrongTriangle U)
    (hU_symm : ∀ i j, U i j = U j i)
    (happrox : ∀ i j, U i j ≤ gauge d r₀ M i j ∧ gauge d r₀ M i j ≤ U i j + η)
    (cuts : (V → Bool) → Prop) (rTour : V) (tour : List V) (ht : IsTour rTour tour)
    (cert : ∀ s, cuts s → (∃ v, s v = false) ∧ (∃ v, s v = true) ∧
      ∃ hIn hOut : ℝ, hIn + 2 * η < hOut ∧
        (∀ i j, s i = true → s j = true → U i j ≤ hIn) ∧
        (∀ i j, s i = false → s j = true → hOut ≤ U i j))
    (opt : ∀ l, IsTour rTour l → pathCost d rTour tour rTour ≤ pathCost d rTour l rTour) :
    ∀ s, cuts s → crossing s rTour tour rTour = 2 := by
  intro s hs
  obtain ⟨⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, _⟩ := cert s hs
  have hne : ∃ v, v ≠ rTour := by
    by_cases h0 : v₀ = rTour
    · refine ⟨v₁, fun h1 => ?_⟩
      rw [h0] at hv₀
      rw [h1] at hv₁
      simp [hv₀] at hv₁
    · exact ⟨v₀, h0⟩
  have hη : 0 ≤ η := by linarith only [(happrox r₀ r₀).1, (happrox r₀ r₀).2]
  have hopt : ∀ l, IsTour rTour l →
      pathCost (gauge d r₀ M) rTour tour rTour ≤ pathCost (gauge d r₀ M) rTour l rTour :=
    opt_reweightOffDiag d (potential d r₀ M) rTour hne tour ht opt
  refine UltrametricUnanchoredCut.every_optimum_all_cuts (gauge d r₀ M) U
    (gauge_symm d r₀ M hd_symm) hU_tri hU_symm (fun i j => (happrox i j).1)
    cuts rTour tour ht ?_ hopt s hs
  intro t ht'
  obtain ⟨hnf, hnt, hIn, hOut, hgap, hInU, hOutU⟩ := cert t ht'
  refine ⟨hnf, hnt, hOut, hIn + η, η, by linarith only [hgap], ?_, hOutU, ?_, ?_⟩
  · intro i j hi hj
    linarith only [hInU i j hi hj, hgap, hη]
  · intro i j hi hj _
    linarith only [(happrox i j).2, hInU i j hi hj]
  · intro i j _ _ _
    linarith only [(happrox i j).2]

/-- Exact cut from single linkage on the shifted table. -/
theorem single_linkage_cut [DecidableEq V] (d U : V → V → ℝ) (r₀ : V) (M η : ℝ)
    (C : Set V) (a rTour : V) (ha : a ∈ C) (hr : rTour ∉ C)
    (hIn hOut s : ℝ)
    (hd_symm : ∀ i j, d i j = d j i)
    (hU_nonneg : ∀ i j, 0 ≤ U i j)
    (hU_tri : StrongTriangle U)
    (happrox : ∀ i j, U i j ≤ gauge d r₀ M i j ∧ gauge d r₀ M i j ≤ U i j + η)
    (hin : ∀ i ∈ C, ∀ j ∈ C, U i j ≤ hIn)
    (hout : ∀ i ∈ C, ∀ j ∉ C, hOut ≤ U i j)
    (hl : hIn + η ≤ s) (hu : s < hOut)
    (hgap : hIn + 2 * η < hOut)
    (tour : List V) (ht : IsTour rTour tour)
    (opt : ∀ l, IsTour rTour l → pathCost d rTour tour rTour ≤ pathCost d rTour l rTour) :
    crossing (PerturbedSingleLinkage.observedSide (gauge d r₀ M) s a) rTour tour rTour = 2 := by
  have hIn_nonneg : 0 ≤ hIn := le_trans (hU_nonneg a a) (hin a ha a ha)
  refine gauge_perturbed_tree_single_linkage d (fun v => d v r₀) (lcaDepth U M) M
    C a rTour ha hr (M - hOut / 2) (M - hIn / 2) η s
    (fun i j _ => by simp only [lcaDepth]; linarith only [hU_nonneg i j])
    (by linarith only [hIn_nonneg])
    hd_symm
    (lcaDepth_strongTriangle U M hU_tri)
    (fun i j hij => offDiag_tree_gauge_interval d U r₀ M η happrox hij)
    (fun i hi j hj _ => by simp only [lcaDepth]; linarith only [hin i hi j hj])
    (fun i hi j hj => by simp only [lcaDepth]; linarith only [hout i hi j hj])
    (by linarith only [hl])
    (by linarith only [hu])
    (by linarith only [hgap])
    tour ht opt

#print axioms gauge_diag
#print axioms gauge_nonneg
#print axioms gauge_symm
#print axioms gauge_approx_ultrametric
#print axioms gauge_properties
#print axioms offDiag_gauge_interval
#print axioms offDiag_tree_gauge_interval
#print axioms every_optimum_all_cuts_of_offDiag_interval
#print axioms every_optimum_all_cuts
#print axioms single_linkage_cut

end HyperbolicGauge
