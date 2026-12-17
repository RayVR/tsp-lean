import UltrametricUnanchoredCut
import PerturbedSingleLinkageTour

namespace GaugeUltrametricCut
open TSPRealTours SelectedCutTours UltrametricOutsideCut UltrametricUnanchoredCut

variable {V : Type*}

/-- Shift every edge cost by the sum of endpoint potentials. -/
def reweight (c : V → V → ℝ) (p : V → ℝ) (i j : V) : ℝ :=
  c i j + p i + p j

theorem pathCost_reweight (c : V → V → ℝ) (p : V → ℝ) (x : V) (xs : List V) (z : V) :
    pathCost (reweight c p) x xs z =
      pathCost c x xs z + p x + p z + 2 * (xs.map p).sum := by
  induction xs generalizing x with
  | nil =>
    simp [pathCost, reweight]
  | cons y ys ih =>
    simp only [pathCost, reweight, ih, List.map_cons, List.sum_cons]
    ring

theorem tour_perm {r : V} {l₁ l₂ : List V} (h₁ : IsTour r l₁) (h₂ : IsTour r l₂) :
    l₁.Perm l₂ := by
  refine (List.perm_ext_iff_of_nodup h₁.1 h₂.1).mpr ?_
  intro v
  constructor
  · intro hv
    have hvr : v ≠ r := fun he => h₁.2.1 (he ▸ hv)
    exact (h₂.2.2 v).resolve_left hvr
  · intro hv
    have hvr : v ≠ r := fun he => h₂.2.1 (he ▸ hv)
    exact (h₁.2.2 v).resolve_left hvr

theorem opt_reweight (c : V → V → ℝ) (p : V → ℝ) (r : V) (tour : List V)
    (ht : IsTour r tour)
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    ∀ l, IsTour r l →
      pathCost (reweight c p) r tour r ≤ pathCost (reweight c p) r l r := by
  intro l hl
  have hsum : (tour.map p).sum = (l.map p).sum :=
    ((tour_perm ht hl).map p).sum_eq
  rw [pathCost_reweight, pathCost_reweight, hsum]
  linarith only [opt l hl]

/-- Unanchored ultrametric cut certification after a vertex-potential gauge shift. -/
theorem gauge_every_optimum_all_cuts (c U : V → V → ℝ) (p : V → ℝ)
    (hc : ∀ i j, c i j = c j i) (hu : StrongTriangle U)
    (hus : ∀ i j, U i j = U j i) (lower : ∀ i j, U i j ≤ reweight c p i j)
    (cuts : (V → Bool) → Prop) (r : V) (tour : List V) (ht : IsTour r tour)
    (cert : ∀ s, cuts s → (∃ v, s v = false) ∧ (∃ v, s v = true) ∧
      ∃ h A B : ℝ, A + B < h ∧
        (∀ i j, s i = true → s j = true → U i j ≤ h) ∧
        (∀ i j, s i = false → s j = true → h ≤ U i j) ∧
        (∀ i j, s i = true → s j = true → i ≠ j → reweight c p i j ≤ A) ∧
        (∀ i j, s i = false → s j = false → i ≠ j → reweight c p i j - U i j ≤ B))
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    ∀ s, cuts s → crossing s r tour r = 2 := by
  refine every_optimum_all_cuts (reweight c p) U ?_ hu hus lower cuts r tour ht cert
    (opt_reweight c p r tour ht opt)
  intro i j
  unfold reweight
  rw [hc i j]
  ring

/-- The width of the error interval controls the necessary depth gap.
The two directed depth bounds can differ because the actual costs are symmetric. -/
theorem tree_interval_all_cuts (c : V → V → ℝ) (depth : V → ℝ)
    (lcaDepth : V → V → ℝ) (lo hi : ℝ)
    (hc : ∀ i j, c i j = c j i)
    (hlca_tri : ∀ i j k, min (lcaDepth i j) (lcaDepth j k) ≤ lcaDepth i k)
    (herr : ∀ i j, c i j - (depth i + depth j - 2 * lcaDepth i j) ∈ Set.Icc lo hi)
    (cuts : (V → Bool) → Prop) (r : V) (tour : List V) (ht : IsTour r tour)
    (cert : ∀ s, cuts s → (∃ v, s v = false) ∧ (∃ v, s v = true) ∧
      ∃ dParent dSub : ℝ, hi - lo < dSub - dParent ∧
        (∀ i j, s i = true → s j = true → dSub ≤ lcaDepth i j) ∧
        (∀ i j, s i = false → s j = true → lcaDepth i j ≤ dParent))
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    ∀ s, cuts s → crossing s r tour r = 2 := by
  let p : V → ℝ := fun v => -depth v
  let L := fun i j => min (lcaDepth i j) (lcaDepth j i)
  let U := fun i j => lo - 2 * L i j
  have htri (i j k : V) : min (L i j) (L j k) ≤ L i k := by
    apply le_min
    · exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans (hlca_tri i j k)
    · rw [min_comm (L i j)]
      exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans (hlca_tri k j i)
  have hu : StrongTriangle U := by
    intro i j k
    have h := htri i j k
    simp only [U]
    rcases le_total (L i j) (L j k) with hij | hjk
    · rw [min_eq_left hij] at h
      exact le_trans (by linarith only [h]) (le_max_left _ _)
    · rw [min_eq_right hjk] at h
      exact le_trans (by linarith only [h]) (le_max_right _ _)
  refine gauge_every_optimum_all_cuts c U p hc hu ?_ ?_ cuts r tour ht ?_ opt
  · intro i j
    simp only [U, L, min_comm (lcaDepth i j)]
  · intro i j
    simp only [U, L, reweight, p]
    rcases le_total (lcaDepth i j) (lcaDepth j i) with hij | hji
    · rw [min_eq_left hij]
      linarith only [(herr i j).1]
    · rw [min_eq_right hji]
      linarith only [(herr j i).1, hc i j]
  · intro s hs
    obtain ⟨hnf, hnt, dParent, dSub, hgap, hSub, hPar⟩ := cert s hs
    have hle : lo ≤ hi := (herr r r).1.trans (herr r r).2
    refine ⟨hnf, hnt, lo - 2*dParent, hi - 2*dSub, hi - lo, by linarith only [hgap],
      ?_, ?_, ?_, ?_⟩
    · intro i j hi hj
      have hin : dSub ≤ L i j := le_min (hSub i j hi hj) (hSub j i hj hi)
      simp only [U]
      linarith only [hin, hgap, hle]
    · intro i j hi hj
      have hout : L i j ≤ dParent := (min_le_left _ _).trans (hPar i j hi hj)
      simp only [U]
      linarith only [hout]
    · intro i j hi hj _
      simp only [reweight, p]
      linarith only [(herr i j).2, hSub i j hi hj]
    · intro i j _ _ _
      have hij : L i j ≤ lcaDepth i j := min_le_left _ _
      simp only [reweight, U, p]
      linarith only [(herr i j).2, hij]

/-- Two-sided errors of magnitude at most `η` cost a depth gap of `2 * η`. -/
theorem perturbed_tree_all_cuts (c : V → V → ℝ) (depth : V → ℝ)
    (lcaDepth : V → V → ℝ) (η : ℝ)
    (hc : ∀ i j, c i j = c j i)
    (hlca_tri : ∀ i j k, min (lcaDepth i j) (lcaDepth j k) ≤ lcaDepth i k)
    (herr : ∀ i j, |c i j - (depth i + depth j - 2 * lcaDepth i j)| ≤ η)
    (cuts : (V → Bool) → Prop) (r : V) (tour : List V) (ht : IsTour r tour)
    (cert : ∀ s, cuts s → (∃ v, s v = false) ∧ (∃ v, s v = true) ∧
      ∃ dParent dSub : ℝ, 2 * η < dSub - dParent ∧
        (∀ i j, s i = true → s j = true → dSub ≤ lcaDepth i j) ∧
        (∀ i j, s i = false → s j = true → lcaDepth i j ≤ dParent))
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    ∀ s, cuts s → crossing s r tour r = 2 := by
  refine tree_interval_all_cuts c depth lcaDepth (-η) η hc hlca_tri
    (fun i j => abs_le.mp (herr i j)) cuts r tour ht ?_ opt
  simpa only [sub_neg_eq_add, ← two_mul] using cert

/-- One-sided perturbed tree metric: the edge-weight margin tightens to `η < dSub - dParent`. -/
theorem perturbed_tree_one_sided_all_cuts (c : V → V → ℝ) (depth : V → ℝ)
    (lcaDepth : V → V → ℝ) (η : ℝ)
    (hc : ∀ i j, c i j = c j i)
    (hlca_tri : ∀ i j k, min (lcaDepth i j) (lcaDepth j k) ≤ lcaDepth i k)
    (herr : ∀ i j,
      depth i + depth j - 2 * lcaDepth i j ≤ c i j ∧
      c i j ≤ depth i + depth j - 2 * lcaDepth i j + η)
    (cuts : (V → Bool) → Prop) (r : V) (tour : List V) (ht : IsTour r tour)
    (cert : ∀ s, cuts s → (∃ v, s v = false) ∧ (∃ v, s v = true) ∧
      ∃ dParent dSub : ℝ, η < dSub - dParent ∧
        (∀ i j, s i = true → s j = true → dSub ≤ lcaDepth i j) ∧
        (∀ i j, s i = false → s j = true → lcaDepth i j ≤ dParent))
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    ∀ s, cuts s → crossing s r tour r = 2 := by
  refine tree_interval_all_cuts c depth lcaDepth 0 η hc hlca_tri ?_
    cuts r tour ht (by simpa only [sub_zero] using cert) opt
  intro i j
  exact ⟨sub_nonneg.mpr (herr i j).1, by linarith only [(herr i j).2]⟩

/-- Off-diagonal reweighting with zero diagonal for single-linkage recovery. -/
def reweightOffDiag [DecidableEq V] (c : V → V → ℝ) (p : V → ℝ) (i j : V) : ℝ :=
  if i = j then 0 else reweight c p i j

/-- Nonnegative zero-diagonal ultrametric from rooted tree LCA depths. -/
def treeUltrametricZero [DecidableEq V] (lcaDepth : V → V → ℝ) (M : ℝ) (i j : V) : ℝ :=
  if i = j then 0 else 2 * M - 2 * lcaDepth i j

theorem treeUltrametricZero_nonneg [DecidableEq V] (lcaDepth : V → V → ℝ) (M : ℝ)
    (hM : ∀ i j, i ≠ j → lcaDepth i j ≤ M) (i j : V) :
    0 ≤ treeUltrametricZero lcaDepth M i j := by
  by_cases hij : i = j
  · simp [treeUltrametricZero, hij]
  · simp only [treeUltrametricZero, if_neg hij]
    linarith only [hM i j hij]

theorem treeUltrametricZero_strongTriangle [DecidableEq V] (lcaDepth : V → V → ℝ) (M : ℝ)
    (hM : ∀ i j, i ≠ j → lcaDepth i j ≤ M)
    (hlca_tri : ∀ i j k, min (lcaDepth i j) (lcaDepth j k) ≤ lcaDepth i k)
    (i j k : V) :
    treeUltrametricZero lcaDepth M i k ≤
      max (treeUltrametricZero lcaDepth M i j) (treeUltrametricZero lcaDepth M j k) := by
  by_cases hik : i = k
  · rw [show treeUltrametricZero lcaDepth M i k = 0 by simp [treeUltrametricZero, hik]]
    exact le_trans (treeUltrametricZero_nonneg lcaDepth M hM i j) (le_max_left _ _)
  · by_cases hij : i = j
    · subst j
      exact le_max_right _ _
    · by_cases hjk : j = k
      · subst k
        exact le_max_left _ _
      · simp only [treeUltrametricZero, if_neg hik, if_neg hij, if_neg hjk]
        have h := hlca_tri i j k
        rcases le_total (lcaDepth i j) (lcaDepth j k) with hle | hle
        · rw [min_eq_left hle] at h
          exact le_trans (by linarith only [h]) (le_max_left _ _)
        · rw [min_eq_right hle] at h
          exact le_trans (by linarith only [h]) (le_max_right _ _)

theorem pathCost_reweightOffDiag [DecidableEq V] (c : V → V → ℝ) (p : V → ℝ)
    (r : V) (hne : ∃ v, v ≠ r) (l : List V) (hl : IsTour r l) :
    pathCost (reweightOffDiag c p) r l r = pathCost (reweight c p) r l r := by
  obtain ⟨v, hvr⟩ := hne
  cases l with
  | nil =>
    exact (hvr ((hl.2.2 v).resolve_right (by simp))).elim
  | cons y ys =>
    have hry : r ≠ y := fun he => hl.2.1 (by simp [he])
    have hrest := pathCost_eq_offDiagonal (reweightOffDiag c p) (reweight c p)
      (fun u w huw => by simp [reweightOffDiag, huw]) y ys r hl.1 hl.2.1
    simp only [pathCost, hrest]
    simp only [reweightOffDiag, if_neg hry]

theorem opt_reweightOffDiag [DecidableEq V] (c : V → V → ℝ) (p : V → ℝ)
    (r : V) (hne : ∃ v, v ≠ r) (tour : List V) (ht : IsTour r tour)
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    ∀ l, IsTour r l →
      pathCost (reweightOffDiag c p) r tour r ≤ pathCost (reweightOffDiag c p) r l r := by
  intro l hl
  rw [pathCost_reweightOffDiag c p r hne tour ht, pathCost_reweightOffDiag c p r hne l hl]
  exact opt_reweight c p r tour ht opt l hl

/-- Single-linkage recovery on a gauge-reweighted one-sided perturbed tree metric. -/
theorem gauge_perturbed_tree_single_linkage [DecidableEq V]
    (c : V → V → ℝ) (depth : V → ℝ) (lcaDepth : V → V → ℝ) (M : ℝ)
    (C : Set V) (a r : V) (ha : a ∈ C) (hr : r ∉ C) (dParent dSub η s : ℝ)
    (hM : ∀ i j, i ≠ j → lcaDepth i j ≤ M) (hMsub : dSub ≤ M)
    (hc : ∀ i j, c i j = c j i)
    (hlca_tri : ∀ i j k, min (lcaDepth i j) (lcaDepth j k) ≤ lcaDepth i k)
    (herr : ∀ i j, i ≠ j →
      depth i + depth j - 2 * lcaDepth i j ≤ c i j ∧
      c i j ≤ depth i + depth j - 2 * lcaDepth i j + η)
    (hin : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → dSub ≤ lcaDepth i j)
    (hout : ∀ i ∈ C, ∀ j ∉ C, lcaDepth i j ≤ dParent)
    (hl : 2 * M - 2 * dSub + η ≤ s) (hu : s < 2 * M - 2 * dParent)
    (hgap : η < dSub - dParent)
    (tour : List V) (ht : IsTour r tour)
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    crossing
      (PerturbedSingleLinkage.observedSide (reweightOffDiag c (fun v => M - depth v)) s a)
      r tour r = 2 := by
  let p : V → ℝ := fun v => M - depth v
  let c₀ := reweightOffDiag c p
  let u₀ := treeUltrametricZero lcaDepth M
  have har : a ≠ r := fun he => hr (he ▸ ha)
  have hη : 0 ≤ η := by linarith only [(herr a r har).1, (herr a r har).2]
  refine PerturbedSingleLinkage.planted_crosses_twice u₀ c₀ C a r ha hr
    (2 * M - 2 * dSub) (2 * M - 2 * dParent) η s hl hu
    (fun v => by simp [u₀, treeUltrametricZero])
    (treeUltrametricZero_nonneg lcaDepth M hM)
    (treeUltrametricZero_strongTriangle lcaDepth M hM hlca_tri)
    ?_ ?_ ?_ ?_ (by linarith only [hgap]) tour ht
    (opt_reweightOffDiag c p r ⟨a, har⟩ tour ht opt)
  · intro i j
    by_cases hij : i = j
    · simp only [u₀, c₀, treeUltrametricZero, reweightOffDiag, if_pos hij]
      exact ⟨le_rfl, by linarith only [hη]⟩
    · simp only [u₀, c₀, treeUltrametricZero, reweightOffDiag, reweight, p, if_neg hij]
      exact ⟨by linarith only [(herr i j hij).1], by linarith only [(herr i j hij).2]⟩
  · intro i j
    by_cases hij : i = j
    · simp [c₀, reweightOffDiag, hij]
    · simp only [c₀, reweightOffDiag, reweight, p, if_neg hij, if_neg (Ne.symm hij)]
      rw [hc i j]
      ring
  · intro i hi j hj
    by_cases hij : i = j
    · simp only [u₀, treeUltrametricZero, if_pos hij]
      linarith only [hMsub]
    · simp only [u₀, treeUltrametricZero, if_neg hij]
      linarith only [hin i hi j hj hij]
  · intro i hi j hj
    have hij : i ≠ j := fun he => hj (he ▸ hi)
    simp only [u₀, treeUltrametricZero, if_neg hij]
    linarith only [hout i hi j hj]

#print axioms pathCost_reweight
#print axioms opt_reweight
#print axioms gauge_every_optimum_all_cuts
#print axioms tree_interval_all_cuts
#print axioms perturbed_tree_all_cuts
#print axioms perturbed_tree_one_sided_all_cuts
#print axioms gauge_perturbed_tree_single_linkage
end GaugeUltrametricCut
