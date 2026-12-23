import FractionalCuts
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Metric edge splits on cut-feasible tables

A symmetric nonnegative table has zero diagonal and a minimum cut weight of 2 on all nonempty cuts `U ≠ univ`.
At a vertex with degree more than 2, a feasible split decreases the entry sum.
For each symmetric metric, this step does not increase the objective.
A compact minimum gives a subtour point with no larger metric cost.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cutWeight_submodular {w : V → V → ℝ}
    (hsym : ∀ u y, w u y = w y u) (A B : Finset V) :
    cutWeight w A + cutWeight w B =
      cutWeight w (A ∩ B) + cutWeight w (A ∪ B) +
        2 * crossWeight w (A \ B) (B \ A) := by
  have h := posimodularity hsym A Bᶜ
  have h1 : A \ Bᶜ = A ∩ B := by ext; simp
  have h2 : Bᶜ \ A = (A ∪ B)ᶜ := by ext; simp [and_comm]
  have h3 : A ∩ Bᶜ = A \ B := by ext; simp
  have h4 : (A ∪ Bᶜ)ᶜ = B \ A := by ext; simp [and_comm]
  rw [cutWeight_compl hsym B, h1, h2, cutWeight_compl hsym (A ∪ B), h3, h4] at h
  exact h

private lemma cutWeight_edgeInd' (p q : V) (U : Finset V) :
    cutWeight (edgeInd p q) U =
      (if p ∈ U ∧ q ∉ U then (1 : ℝ) else 0) +
        (if q ∈ U ∧ p ∉ U then 1 else 0) := by
  unfold cutWeight crossWeight edgeInd
  simp_rw [sum_add_distrib, sum_ite_pair]
  simp only [Finset.mem_compl]

private lemma sum_edgeInd_total (p q : V) :
    (∑ u : V, ∑ y : V, edgeInd p q u y) = 2 := by
  unfold edgeInd
  simp_rw [sum_add_distrib, sum_ite_pair]
  simp
  norm_num

omit [DecidableEq V] in
private lemma objective_linear' (c x y : V → V → ℝ) (t : ℝ) :
    objective c (fun u v ↦ x u v + t * y u v) =
      objective c x + t * objective c y := by
  unfold objective
  have hterm : ∀ u v : V,
      c u v * (x u v + t * y u v) = c u v * x u v + t * (c u v * y u v) := by
    intro u v
    ring
  simp_rw [hterm, sum_add_distrib, ← mul_sum]
  ring

omit [Fintype V] [DecidableEq V] in
private lemma metric_nonneg {c : V → V → ℝ}
    (hcsym : ∀ u y, c u y = c y u)
    (hctri : ∀ u y z, c u z ≤ c u y + c y z) (u y : V) :
    0 ≤ c u y := by
  linarith [hctri u y u, hctri u u u, hcsym u y]

omit [Fintype V] in
private lemma affordable_arm {w : V → V → ℝ} (hs : ∀ i j, w i j = w j i)
    (hp : ∀ i j, 0 ≤ w i j) {v a : V} (hva : v ≠ a) {t : ℝ} (ha : t ≤ w v a) (i j : V) :
    t * edgeInd v a i j ≤ w i j := by
  by_cases h : (i = v ∧ j = a) ∨ (i = a ∧ j = v)
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [edgeInd,hva] using ha
    · simpa [edgeInd,hva, Ne.symm hva] using (ha.trans_eq (hs _ _))
  · have h₁ : ¬(i = v ∧ j = a) := fun p ↦ h (Or.inl p)
    have h₂ : ¬(i = a ∧ j = v) := fun p ↦ h (Or.inr p)
    simpa [edgeInd,h₁,h₂] using hp i j

omit [Fintype V] in
private lemma disjoint_arms {v a b : V} (hab : a ≠ b) (i j : V) :
    edgeInd v a i j = 0 ∨ edgeInd v b i j = 0 := by
  by_cases h : (i = v ∧ j = a) ∨ (i = a ∧ j = v)
  · right
    have h₁ : ¬(i = v ∧ j = b) := by
      rintro ⟨hi,hj⟩
      rcases h with ⟨_,ha⟩ | ⟨ha,hv⟩
      · exact hab (ha.symm.trans hj)
      · exact hab (ha.symm.trans (hi.trans (hv.symm.trans hj)))
    have h₂ : ¬(i = b ∧ j = v) := by
      rintro ⟨hi,hj⟩
      rcases h with ⟨hv,ha⟩ | ⟨ha,_⟩
      · exact hab (ha.symm.trans (hj.trans (hv.symm.trans hi)))
      · exact hab (ha.symm.trans hi)
    simp [edgeInd,h₁,h₂]
  · have h₁ : ¬(i = v ∧ j = a) := fun p ↦ h (Or.inl p)
    have h₂ : ¬(i = a ∧ j = v) := fun p ↦ h (Or.inr p)
    exact Or.inl (by simp [edgeInd,h₁,h₂])

/-- If the arms and the cut slack suffice, the split preserves feasibility.
The objective cannot increase for a symmetric metric. -/
theorem metric_split_by {w : V → V → ℝ}
    (hsym : ∀ u z, w u z = w z u) (hdiag : ∀ u, w u u = 0)
    (hnn : ∀ u z, 0 ≤ w u z)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w U)
    {v a b : V} (hva : v ≠ a) (hvb : v ≠ b)
    {t : ℝ} (ht : 0 < t) (ha : t ≤ w v a) (hb : t ≤ w v b)
    (hab : a ≠ b ∨ 2 * t ≤ w v a)
    (hslack : ∀ S : Finset V, v ∉ S → a ∈ S → b ∈ S → 2 + 2 * t ≤ cutWeight w S) :
    ∃ w' : V → V → ℝ,
      (∀ u z, w' u z = w' z u) ∧
      (∀ u, w' u u = 0) ∧
      (∀ u z, 0 ≤ w' u z) ∧
      (∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w' U) ∧
      (∑ u, ∑ z, w' u z) < (∑ u, ∑ z, w u z) ∧
      (∀ c : V → V → ℝ, (∀ x y, c x y = c y x) →
        (∀ x y z, c x z ≤ c x y + c y z) → objective c w' ≤ objective c w) ∧
      (∀ u z, ∃ k : ℤ, w' u z = w u z + t * k) ∧
      (∀ U, cutWeight w' U = cutWeight w U ∨ cutWeight w' U = cutWeight w U - 2 * t) ∧
      (∀ i, w' v i ≤ w v i) ∧ w' v a + t ≤ w v a ∧
      ∀ u, u ≠ v → w v u = 0 → ∀ i, w' u i = w u i := by
  let e : V → V → ℝ := if a = b then fun _ _ ↦ 0 else edgeInd a b
  let δ : V → V → ℝ := fun i j ↦ e i j - edgeInd v a i j - edgeInd v b i j
  let w' : V → V → ℝ := fun i j ↦ w i j + t * δ i j
  have hchange (U : Finset V) : cutWeight w' U =
      cutWeight w U + t * (cutWeight (edgeInd a b) U -
          cutWeight (edgeInd v a) U - cutWeight (edgeInd v b) U) := by
    have heq : cutWeight e U = cutWeight (edgeInd a b) U := by
      by_cases h : a = b
      · have hz : cutWeight (fun _ _ : V ↦ (0 : ℝ)) U = 0 := by
          simp [cutWeight, crossWeight]
        simp [e,h,hz,cutWeight_edgeInd']
      · simp [e,h]
    dsimp only [w']
    rw [cutWeight_linear, ← heq]
    unfold cutWeight crossWeight δ
    simp_rw [sum_sub_distrib]
  refine ⟨w', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hes : e i j = e j i := by
      by_cases h : a = b <;> simp [e,h,edgeInd_symm a b i j]
    dsimp only [w', δ]
    rw [hsym i j, hes, edgeInd_symm v a i j, edgeInd_symm v b i j]
  · intro i
    have hed : e i i = 0 := by
      by_cases h : a = b
      · simp [e,h]
      · simp [e,h,edgeInd_diag_zero h]
    simp [w',δ,hdiag,hed,edgeInd_diag_zero hva,edgeInd_diag_zero hvb]
  · intro i j
    have hen : 0 ≤ t * e i j := by
      by_cases h : a = b
      · simp [e,h]
      · apply mul_nonneg ht.le
        simp only [e, if_neg h, edgeInd]
        split_ifs <;> norm_num
    dsimp only [w',δ]
    by_cases h : a = b
    · subst b
      linarith [affordable_arm hsym hnn hva (hab.resolve_left (not_ne_iff.mpr rfl)) i j]
    · rcases disjoint_arms (v := v) h i j with hz | hz
      · rw [hz]
        linarith [affordable_arm hsym hnn hvb hb i j]
      · rw [hz]
        linarith [affordable_arm hsym hnn hva ha i j]
  · intro U hU hUn
    rw [hchange,cutWeight_edgeInd',cutWeight_edgeInd',cutWeight_edgeInd']
    have h0 := hcut U hU hUn
    by_cases hv : v ∈ U <;> by_cases h₁ : a ∈ U <;> by_cases h₂ : b ∈ U <;>
      simp [hv,h₁,h₂] <;> try linarith
    · have h := hslack Uᶜ (by simp [hv]) (by simp [h₁]) (by simp [h₂])
      rw [cutWeight_compl hsym U] at h
      linarith
    · linarith [hslack U hv h₁ h₂]
  · have he : (∑ i, ∑ j, e i j) ≤ 2 := by
      by_cases h : a = b <;> simp [e,h,sum_edgeInd_total]
    have hd : (∑ i, ∑ j, δ i j) ≤ -2 := by
      simp only [δ, sum_sub_distrib,sum_edgeInd_total]
      linarith
    simp only [w', sum_add_distrib, ← mul_sum]
    nlinarith
  · intro c hs htri
    have he : objective c e ≤ c a b := by
      by_cases h : a = b
      · simpa [e, h, objective] using metric_nonneg hs htri b b
      · simp only [e, if_neg h, objective_edgeInd hs, le_refl]
    have ht' := htri a v b
    rw [hs a v] at ht'
    have hd : objective c δ ≤ 0 := by
      have h : δ = fun i j ↦ (e i j + (-1) * edgeInd v a i j) +
          (-1) * edgeInd v b i j := by funext i j; dsimp [δ]; ring
      rw [h, objective_linear', objective_linear', objective_edgeInd hs, objective_edgeInd hs]
      linarith
    dsimp only [w']
    rw [objective_linear']
    nlinarith
  · intro i j
    have h (p q : V) : ∃ k : ℤ, edgeInd p q i j = k := by
      refine ⟨(if i = p ∧ j = q then 1 else 0) + (if i = q ∧ j = p then 1 else 0), ?_⟩
      simp [edgeInd]
    have he : ∃ k : ℤ, e i j = k := by
      by_cases h' : a = b
      · exact ⟨0, by simp [e,h']⟩
      · simpa [e,h'] using h a b
    obtain ⟨u, hu⟩ := he
    obtain ⟨z, hz⟩ := h v a
    obtain ⟨r, hr⟩ := h v b
    exact ⟨u-z-r, by simp [w', δ, hu, hz, hr]⟩
  · intro U
    rw [hchange, cutWeight_edgeInd', cutWeight_edgeInd', cutWeight_edgeInd']
    by_cases hv : v ∈ U <;> by_cases h₁ : a ∈ U <;> by_cases h₂ : b ∈ U <;>
      simp [hv,h₁,h₂] <;> right <;> ring

  · intro i
    have hz : e v i = 0 := by by_cases h : a = b <;> simp [e,h,edgeInd,hva,hvb]
    dsimp only [w',δ]
    rw [hz]
    linarith only [mul_nonneg ht.le (edgeInd_nonneg v a v i),
      mul_nonneg ht.le (edgeInd_nonneg v b v i)]
  · have hz : e v a = 0 := by by_cases h : a = b <;> simp [e,h,edgeInd,hva,hvb]
    have ho : edgeInd v a v a = 1 := by simp [edgeInd,hva]
    dsimp only [w',δ]
    rw [hz,ho]
    linarith only [mul_nonneg ht.le (edgeInd_nonneg v b v a)]
  · intro u huv hu i
    have hua : u ≠ a := by rintro rfl; linarith
    have hub : u ≠ b := by rintro rfl; linarith
    by_cases h : a = b <;> simp [w',δ,e,h,edgeInd,hua,hub,huv]

/-- A vertex of positive degree has a positive edge. -/
theorem degree_pos_neighbor {w : V → V → ℝ} (hnonneg : ∀ u y, 0 ≤ w u y)
    {v : V} (hv : 0 < degree w v) : ∃ a : V, a ≠ v ∧ 0 < w v a := by
  classical
  by_contra hnone
  push_neg at hnone
  have hdeg0 : degree w v = 0 := by
    unfold degree cutWeight crossWeight
    rw [sum_singleton]
    refine sum_eq_zero fun y hy ↦ ?_
    have hyv : y ≠ v := by simpa using hy
    exact le_antisymm (hnone y hyv) (hnonneg v y)
  linarith

/-- Select the first arm at a vertex of degree above two.
The second arm can avoid all tight shores that contain the first neighbor but omit the vertex. -/
theorem exists_unblocked_split_partner
    {w : V → V → ℝ} (hsym : ∀ u y, w u y = w y u)
    (hnonneg : ∀ u y, 0 ≤ w u y)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w U)
    {v : V} (hv : 2 < degree w v) {a : V} (hav : a ≠ v) (ha : 0 < w v a) :
    ∃ b : V, b ≠ v ∧ 0 < w v b ∧
      ∀ A : Finset V, v ∉ A → a ∈ A → b ∈ A → 2 < cutWeight w A := by
  classical
  by_contra hno
  push_neg at hno
  obtain ⟨A₀, hvA₀, haA₀, _, hA₀le⟩ := hno a hav ha
  have hA₀proper : A₀ ≠ univ := fun heq ↦ hvA₀ (heq.symm ▸ mem_univ v)
  have hA₀tight : cutWeight w A₀ = 2 :=
    le_antisymm hA₀le (hcut A₀ ⟨a, haA₀⟩ hA₀proper)
  let F : Finset (Finset V) :=
    univ.filter fun A ↦ v ∉ A ∧ a ∈ A ∧ cutWeight w A = 2
  have hFne : F.Nonempty :=
    ⟨A₀, mem_filter.mpr ⟨mem_univ A₀, hvA₀, haA₀, hA₀tight⟩⟩
  obtain ⟨M, hMF, hMmax⟩ := exists_max_image F card hFne
  obtain ⟨hvM, haM, hMcut⟩ := (mem_filter.mp hMF).2
  have hcap : ∀ b : V, b ≠ v → 0 < w v b → b ∈ M := by
    intro b hbv hb
    obtain ⟨B, hvB, haB, hbB, hBle⟩ := hno b hbv hb
    have hBproper : B ≠ univ := fun heq ↦ hvB (heq.symm ▸ mem_univ v)
    have hBtight : cutWeight w B = 2 :=
      le_antisymm hBle (hcut B ⟨a, haB⟩ hBproper)
    have hIne : (M ∩ B).Nonempty := ⟨a, mem_inter.mpr ⟨haM, haB⟩⟩
    have hIproper : M ∩ B ≠ univ := by
      intro heq
      have hvI : v ∈ M ∩ B := heq.symm ▸ mem_univ v
      exact hvM (mem_inter.mp hvI).1
    have hUne : (M ∪ B).Nonempty := ⟨a, mem_union_left B haM⟩
    have hvU : v ∉ M ∪ B := by simp [hvM, hvB]
    have hUproper : M ∪ B ≠ univ := fun heq ↦ hvU (heq.symm ▸ mem_univ v)
    have hIcut : 2 ≤ cutWeight w (M ∩ B) := hcut (M ∩ B) hIne hIproper
    have hUcut : 2 ≤ cutWeight w (M ∪ B) := hcut (M ∪ B) hUne hUproper
    have hcross : 0 ≤ crossWeight w (M \ B) (B \ M) := by
      unfold crossWeight
      exact sum_nonneg fun u _ ↦ sum_nonneg fun y _ ↦ hnonneg u y
    have hsub := cutWeight_submodular hsym M B
    have hUtight : cutWeight w (M ∪ B) = 2 := by linarith
    have hUF : M ∪ B ∈ F :=
      mem_filter.mpr ⟨mem_univ _, hvU, mem_union_left B haM, hUtight⟩
    have hcard_le : (M ∪ B).card ≤ M.card := hMmax (M ∪ B) hUF
    by_contra hbM
    have hlt : M.card < (M ∪ B).card := card_lt_card
      ⟨subset_union_left, fun hsub' ↦ hbM (hsub' (mem_union_right M hbB))⟩
    omega
  have hMsub : M ⊆ ({v} : Finset V)ᶜ := by
    intro u hu
    rw [Finset.mem_compl, mem_singleton]
    rintro rfl
    exact hvM hu
  have hdeg_eq : degree w v = ∑ u ∈ M, w v u := by
    unfold degree cutWeight crossWeight
    rw [sum_singleton]
    symm
    refine sum_subset hMsub fun u hu huM ↦ ?_
    have huv : u ≠ v := by simpa using hu
    have hnpos : ¬ 0 < w v u := fun hp ↦ huM (hcap u huv hp)
    exact le_antisymm (le_of_not_gt hnpos) (hnonneg v u)
  have hdeg_le : degree w v ≤ cutWeight w M := by
    rw [hdeg_eq]
    unfold cutWeight crossWeight
    calc
      ∑ u ∈ M, w v u = ∑ u ∈ M, w u v := sum_congr rfl fun u _ ↦ hsym v u
      _ ≤ ∑ u ∈ M, ∑ y ∈ Mᶜ, w u y := by
        refine sum_le_sum fun u _ ↦ ?_
        exact single_le_sum (fun y _ ↦ hnonneg u y) (Finset.mem_compl.mpr hvM)
  linarith

/-- At a vertex `v` with degree more than 2, a feasible table `w'` decreases
the entry sum. For each symmetric metric, `objective c w' ≤ objective c w`. -/
theorem metric_split_step
    {w : V → V → ℝ} (hsym : ∀ u y, w u y = w y u)
    (hdiag : ∀ u, w u u = 0) (hnonneg : ∀ u y, 0 ≤ w u y)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w U)
    {v : V} (hv : 2 < degree w v) :
    ∃ w' : V → V → ℝ,
      (∀ u y, w' u y = w' y u) ∧
      (∀ u, w' u u = 0) ∧
      (∀ u y, 0 ≤ w' u y) ∧
      (∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w' U) ∧
      (∑ u, ∑ y, w' u y) < ∑ u, ∑ y, w u y ∧
      ∀ c : V → V → ℝ, (∀ x y, c x y = c y x) →
        (∀ x y z, c x z ≤ c x y + c y z) →
        objective c w' ≤ objective c w := by
  classical
  obtain ⟨a, hav, ha⟩ := degree_pos_neighbor hnonneg ((by norm_num : (0 : ℝ) < 2).trans hv)
  obtain ⟨b, hbv, hb, hunblocked⟩ :=
    exists_unblocked_split_partner hsym hnonneg hcut hv hav ha
  have hva : v ≠ a := hav.symm
  have hvb : v ≠ b := hbv.symm
  let S : Finset (Finset V) := univ.filter fun A ↦ v ∉ A ∧ a ∈ A ∧ b ∈ A
  have hSne : S.Nonempty := by
    refine ⟨{a, b}, mem_filter.mpr ⟨mem_univ _, ?_, by simp, by simp⟩⟩
    simp [hva, hvb]
  obtain ⟨A₀, hA₀S, hA₀min⟩ := exists_min_image S (cutWeight w) hSne
  obtain ⟨hvA₀, haA₀, hbA₀⟩ := (mem_filter.mp hA₀S).2
  have hslack₀ : 0 < cutWeight w A₀ - 2 := sub_pos.mpr (hunblocked A₀ hvA₀ haA₀ hbA₀)
  let t := min (min (w v a) (w v b)) (cutWeight w A₀ - 2) / 2
  have ht : 0 < t := half_pos (lt_min (lt_min ha hb) hslack₀)
  have htwo : 2 * t ≤ min (min (w v a) (w v b)) (cutWeight w A₀ - 2) := by
    dsimp only [t]
    linarith
  obtain ⟨⟨ha', hb'⟩, he⟩ := (show (2 * t ≤ w v a ∧ 2 * t ≤ w v b) ∧
      2 * t ≤ cutWeight w A₀ - 2 from by simpa only [le_min_iff] using htwo)
  have hslack (A : Finset V) (hv : v ∉ A) (hh : a ∈ A) (hi : b ∈ A) :
      2 + 2 * t ≤ cutWeight w A := by
    have h := hA₀min A (mem_filter.mpr ⟨mem_univ _, hv, hh, hi⟩)
    linarith
  obtain ⟨w', hs, hd, hp, hq, hl, hc, _⟩ :=
    metric_split_by hsym hdiag hnonneg hcut hva hvb ht (by linarith) (by linarith)
      (.inr ha') hslack
  exact ⟨w', hs, hd, hp, hq, hl, hc⟩

/-- Each cut-feasible symmetric table has a subtour point `x` with no larger
entry sum. For each symmetric metric, `objective c x ≤ objective c w`. -/
theorem exists_subtourFeasible_of_cuts [Nontrivial V]
    {w : V → V → ℝ} (hsym : ∀ u y, w u y = w y u)
    (hdiag : ∀ u, w u u = 0) (hnonneg : ∀ u y, 0 ≤ w u y)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w U) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∑ u, ∑ y, x u y) ≤ ∑ u, ∑ y, w u y ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        (∀ a b d, c a d ≤ c a b + c b d) →
        objective c x ≤ objective c w := by
  let S : ℝ := ∑ u, ∑ y, w u y
  let K : Set (V → V → ℝ) :=
    {z | (∀ u y, z u y = z y u) ∧
      (∀ u, z u u = 0) ∧
      (∀ u y, 0 ≤ z u y) ∧
      (∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight z U) ∧
      (∑ u, ∑ y, z u y) ≤ S ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        (∀ a b d, c a d ≤ c a b + c b d) →
        objective c z ≤ objective c w}
  have hcoord (u y : V) : Continuous (fun z : V → V → ℝ ↦ z u y) :=
    (continuous_apply y).comp (continuous_apply u)
  have hsum_cont : Continuous (fun z : V → V → ℝ ↦ ∑ u, ∑ y, z u y) :=
    continuous_finset_sum _ fun u _ ↦ continuous_finset_sum _ fun y _ ↦ hcoord u y
  have hcut_cont (U : Finset V) : Continuous (fun z : V → V → ℝ ↦ cutWeight z U) := by
    unfold cutWeight crossWeight
    exact continuous_finset_sum _ fun u _ ↦ continuous_finset_sum _ fun y _ ↦ hcoord u y
  have hobj_cont (c : V → V → ℝ) : Continuous (fun z : V → V → ℝ ↦ objective c z) := by
    unfold objective
    exact continuous_const.mul
      (continuous_finset_sum _ fun u _ ↦ continuous_finset_sum _ fun y _ ↦
        continuous_const.mul (hcoord u y))
  have hKclosed : IsClosed K := by
    simp only [K, Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
    · exact isClosed_iInter fun u ↦ isClosed_iInter fun y ↦
        isClosed_eq (hcoord u y) (hcoord y u)
    · exact isClosed_iInter fun u ↦ isClosed_eq (hcoord u u) continuous_const
    · exact isClosed_iInter fun u ↦ isClosed_iInter fun y ↦
        isClosed_le continuous_const (hcoord u y)
    · exact isClosed_iInter fun U ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (hcut_cont U)
    · exact isClosed_le hsum_cont continuous_const
    · exact isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le (hobj_cont c) continuous_const
  have hKbox : K ⊆ Set.Icc (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ S) := by
    rintro z ⟨_, _, hznn, _, hzsum, _⟩
    refine ⟨hznn, fun u y ↦ ?_⟩
    have h1 : z u y ≤ ∑ b : V, z u b :=
      single_le_sum (fun b _ ↦ hznn u b) (mem_univ y)
    have h2 : (∑ b : V, z u b) ≤ ∑ a : V, ∑ b : V, z a b :=
      single_le_sum (fun a _ ↦ sum_nonneg fun b _ ↦ hznn a b) (mem_univ u)
    exact le_trans (le_trans h1 h2) hzsum
  have hKcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hKclosed hKbox
  have hwK : w ∈ K := ⟨hsym, hdiag, hnonneg, hcut, le_rfl, fun _ _ _ ↦ le_rfl⟩
  obtain ⟨x, hxK, hxmin⟩ :=
    hKcompact.exists_isMinOn ⟨w, hwK⟩ hsum_cont.continuousOn
  obtain ⟨hxsym, hxdiag, hxnn, hxcut, hxsum, hxcost⟩ := hxK
  have hxdeg : ∀ v : V, degree x v = 2 := by
    intro v
    obtain ⟨u, huv⟩ := exists_ne v
    have hvproper : ({v} : Finset V) ≠ univ := by
      intro heq
      have hu : u ∈ ({v} : Finset V) := heq.symm ▸ mem_univ u
      exact huv (mem_singleton.mp hu)
    have hge : 2 ≤ degree x v := hxcut {v} (singleton_nonempty v) hvproper
    rcases lt_or_eq_of_le hge with hgt | heq
    · obtain ⟨x', hsym', hdiag', hnn', hcut', hsum', hcost'⟩ :=
        metric_split_step hxsym hxdiag hxnn hxcut hgt
      have hx'K : x' ∈ K :=
        ⟨hsym', hdiag', hnn', hcut', le_trans hsum'.le hxsum,
          fun c hcs hct ↦ le_trans (hcost' c hcs hct) (hxcost c hcs hct)⟩
      exact False.elim ((not_lt_of_ge (hxmin hx'K)) hsum')
    · exact heq.symm
  exact ⟨x, ⟨hxsym, hxdiag, hxnn, hxdeg, hxcut⟩, hxsum, hxcost⟩

#print axioms degree_pos_neighbor
#print axioms exists_unblocked_split_partner
#print axioms metric_split_by
#print axioms metric_split_step
#print axioms exists_subtourFeasible_of_cuts

end

end FractionalCuts
