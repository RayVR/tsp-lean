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

/-- A vertex `v` with degree more than 2 has positive neighbors `a` and `b`
(possibly equal). No tight shore without `v` contains `a` and `b`. -/
theorem exists_unblocked_split_pair
    {w : V → V → ℝ} (hsym : ∀ u y, w u y = w y u)
    (hnonneg : ∀ u y, 0 ≤ w u y)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w U)
    {v : V} (hv : 2 < degree w v) :
    ∃ a b : V, a ≠ v ∧ b ≠ v ∧ 0 < w v a ∧ 0 < w v b ∧
      ∀ A : Finset V, v ∉ A → a ∈ A → b ∈ A → 2 < cutWeight w A := by
  classical
  have hpos_ex : ∃ a : V, a ≠ v ∧ 0 < w v a := by
    by_contra hnone
    push_neg at hnone
    have hdeg0 : degree w v = 0 := by
      unfold degree cutWeight crossWeight
      rw [sum_singleton]
      refine sum_eq_zero fun y hy ↦ ?_
      have hyv : y ≠ v := by simpa using hy
      exact le_antisymm (hnone y hyv) (hnonneg v y)
    linarith
  obtain ⟨a, hav, ha⟩ := hpos_ex
  by_contra hno
  push_neg at hno
  obtain ⟨A₀, hvA₀, haA₀, _, hA₀le⟩ := hno a a hav hav ha ha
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
    obtain ⟨B, hvB, haB, hbB, hBle⟩ := hno a b hav hbv ha hb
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
  obtain ⟨a, b, hav, hbv, ha, hb, hunblocked⟩ :=
    exists_unblocked_split_pair hsym hnonneg hcut hv
  have hva : v ≠ a := hav.symm
  have hvb : v ≠ b := hbv.symm
  by_cases hab : a = b
  · subst hab
    let S : Finset (Finset V) := univ.filter fun A ↦ v ∉ A ∧ a ∈ A
    have hSne : S.Nonempty := by
      refine ⟨{a}, mem_filter.mpr ⟨mem_univ _, ?_, mem_singleton_self a⟩⟩
      simp [hva]
    obtain ⟨A₀, hA₀S, hA₀min⟩ := exists_min_image S (fun A ↦ cutWeight w A - 2) hSne
    obtain ⟨hvA₀, haA₀⟩ := (mem_filter.mp hA₀S).2
    have hslack₀ : 0 < cutWeight w A₀ - 2 := by
      linarith [hunblocked A₀ hvA₀ haA₀ haA₀]
    let ε : ℝ := min (w v a) (cutWeight w A₀ - 2)
    have hεpos : 0 < ε := lt_min ha hslack₀
    have hεva : ε ≤ w v a := min_le_left _ _
    have hεcut : ∀ A ∈ S, ε ≤ cutWeight w A - 2 := fun A hA ↦
      le_trans (min_le_right _ _) (hA₀min A hA)
    let w' : V → V → ℝ := fun u y ↦ w u y + (-ε) * edgeInd v a u y
    refine ⟨w', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u y
      dsimp only [w']
      rw [hsym u y, edgeInd_symm v a u y]
    · intro u
      dsimp only [w']
      rw [hdiag u, edgeInd_diag_zero hva u]
      ring
    · intro u y
      dsimp only [w']
      by_cases h1 : (u = v ∧ y = a) ∨ (u = a ∧ y = v)
      · have hind : edgeInd v a u y = 1 := by
          unfold edgeInd
          rcases h1 with ⟨hu, hy⟩ | ⟨hu, hy⟩ <;> simp [hu, hy, hva, hva.symm]
        have hw : w u y = w v a := by
          rcases h1 with ⟨hu, hy⟩ | ⟨hu, hy⟩
          · rw [hu, hy]
          · rw [hu, hy, hsym a v]
        rw [hind, hw]
        linarith
      · have h1a : ¬ (u = v ∧ y = a) := fun h ↦ h1 (Or.inl h)
        have h1b : ¬ (u = a ∧ y = v) := fun h ↦ h1 (Or.inr h)
        have hind : edgeInd v a u y = 0 := by simp [edgeInd, h1a, h1b]
        rw [hind]
        linarith [hnonneg u y]
    · intro U hUne hUproper
      change 2 ≤ cutWeight (fun u y ↦ w u y + (-ε) * edgeInd v a u y) U
      rw [cutWeight_linear, cutWeight_edgeInd']
      by_cases hvU : v ∈ U <;> by_cases haU : a ∈ U
      · simp [hvU, haU]
        exact hcut U hUne hUproper
      · have hUcS : Uᶜ ∈ S :=
          mem_filter.mpr ⟨mem_univ _, by simp [hvU], by simp [haU]⟩
        have hεU := hεcut Uᶜ hUcS
        rw [cutWeight_compl hsym U] at hεU
        simp [hvU, haU]
        linarith
      · have hUS : U ∈ S := mem_filter.mpr ⟨mem_univ _, hvU, haU⟩
        have hεU := hεcut U hUS
        simp [hvU, haU]
        linarith
      · simp [hvU, haU]
        exact hcut U hUne hUproper
    · dsimp only [w']
      simp_rw [sum_add_distrib, ← mul_sum, sum_edgeInd_total]
      linarith
    · intro c hcsym hctri
      change objective c (fun u y ↦ w u y + (-ε) * edgeInd v a u y) ≤ objective c w
      rw [objective_linear', objective_edgeInd hcsym]
      have hcva : 0 ≤ c v a := metric_nonneg hcsym hctri v a
      nlinarith
  · let S : Finset (Finset V) := univ.filter fun A ↦ v ∉ A ∧ a ∈ A ∧ b ∈ A
    have hSne : S.Nonempty := by
      refine ⟨{a, b}, mem_filter.mpr ⟨mem_univ _, ?_, by simp, by simp⟩⟩
      simp [hva, hvb]
    obtain ⟨A₀, hA₀S, hA₀min⟩ :=
      exists_min_image S (fun A ↦ (cutWeight w A - 2) / 2) hSne
    obtain ⟨hvA₀, haA₀, hbA₀⟩ := (mem_filter.mp hA₀S).2
    have hslack₀ : 0 < (cutWeight w A₀ - 2) / 2 := by
      linarith [hunblocked A₀ hvA₀ haA₀ hbA₀]
    let ε : ℝ := min (min (w v a) (w v b)) ((cutWeight w A₀ - 2) / 2)
    have hεpos : 0 < ε := lt_min (lt_min ha hb) hslack₀
    have hεva : ε ≤ w v a := le_trans (min_le_left _ _) (min_le_left _ _)
    have hεvb : ε ≤ w v b := le_trans (min_le_left _ _) (min_le_right _ _)
    have hεcut : ∀ A ∈ S, ε ≤ (cutWeight w A - 2) / 2 := fun A hA ↦
      le_trans (min_le_right _ _) (hA₀min A hA)
    let δ : V → V → ℝ := fun u y ↦ edgeInd a b u y - edgeInd v a u y - edgeInd v b u y
    let w' : V → V → ℝ := fun u y ↦ w u y + ε * δ u y
    refine ⟨w', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u y
      dsimp only [w', δ]
      rw [hsym u y, edgeInd_symm a b u y, edgeInd_symm v a u y, edgeInd_symm v b u y]
    · intro u
      dsimp only [w', δ]
      rw [hdiag u, edgeInd_diag_zero hab u, edgeInd_diag_zero hva u,
        edgeInd_diag_zero hvb u]
      ring
    · intro u y
      dsimp only [w', δ]
      have hab_nn : 0 ≤ edgeInd a b u y := edgeInd_nonneg a b u y
      by_cases h1 : (u = v ∧ y = a) ∨ (u = a ∧ y = v)
      · have hva_eq : edgeInd v a u y = 1 := by
          unfold edgeInd
          rcases h1 with ⟨hu, hy⟩ | ⟨hu, hy⟩ <;> simp [hu, hy, hva, hva.symm]
        have hvb_eq : edgeInd v b u y = 0 := by
          unfold edgeInd
          rcases h1 with ⟨hu, hy⟩ | ⟨hu, hy⟩ <;>
            simp [hu, hy, hab, Ne.symm hab, hvb, hvb.symm]
        have hw : w u y = w v a := by
          rcases h1 with ⟨hu, hy⟩ | ⟨hu, hy⟩
          · rw [hu, hy]
          · rw [hu, hy, hsym a v]
        rw [hva_eq, hvb_eq, hw]
        nlinarith
      · by_cases h2 : (u = v ∧ y = b) ∨ (u = b ∧ y = v)
        · have hva_eq : edgeInd v a u y = 0 := by
            unfold edgeInd
            rcases h2 with ⟨hu, hy⟩ | ⟨hu, hy⟩ <;>
              simp [hu, hy, hab, Ne.symm hab, hva, hva.symm]
          have hvb_eq : edgeInd v b u y = 1 := by
            unfold edgeInd
            rcases h2 with ⟨hu, hy⟩ | ⟨hu, hy⟩ <;> simp [hu, hy, hvb, hvb.symm]
          have hw : w u y = w v b := by
            rcases h2 with ⟨hu, hy⟩ | ⟨hu, hy⟩
            · rw [hu, hy]
            · rw [hu, hy, hsym b v]
          rw [hva_eq, hvb_eq, hw]
          nlinarith
        · have h1a : ¬ (u = v ∧ y = a) := fun h ↦ h1 (Or.inl h)
          have h1b : ¬ (u = a ∧ y = v) := fun h ↦ h1 (Or.inr h)
          have h2a : ¬ (u = v ∧ y = b) := fun h ↦ h2 (Or.inl h)
          have h2b : ¬ (u = b ∧ y = v) := fun h ↦ h2 (Or.inr h)
          have hva_eq : edgeInd v a u y = 0 := by simp [edgeInd, h1a, h1b]
          have hvb_eq : edgeInd v b u y = 0 := by simp [edgeInd, h2a, h2b]
          rw [hva_eq, hvb_eq]
          nlinarith [hnonneg u y]
    · intro U hUne hUproper
      change 2 ≤ cutWeight (fun u y ↦ w u y + ε * δ u y) U
      rw [cutWeight_linear]
      have hcutδ : cutWeight δ U =
          cutWeight (edgeInd a b) U - cutWeight (edgeInd v a) U -
            cutWeight (edgeInd v b) U := by
        unfold cutWeight crossWeight δ
        simp_rw [sum_sub_distrib]
      rw [hcutδ, cutWeight_edgeInd', cutWeight_edgeInd', cutWeight_edgeInd']
      by_cases hvU : v ∈ U <;> by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
      · simp [hvU, haU, hbU]
        exact hcut U hUne hUproper
      · simp [hvU, haU, hbU]
        exact hcut U hUne hUproper
      · simp [hvU, haU, hbU]
        exact hcut U hUne hUproper
      · have hUcS : Uᶜ ∈ S :=
          mem_filter.mpr ⟨mem_univ _, by simp [hvU], by simp [haU], by simp [hbU]⟩
        have hεU := hεcut Uᶜ hUcS
        rw [cutWeight_compl hsym U] at hεU
        simp [hvU, haU, hbU]
        linarith
      · have hUS : U ∈ S := mem_filter.mpr ⟨mem_univ _, hvU, haU, hbU⟩
        have hεU := hεcut U hUS
        simp [hvU, haU, hbU]
        linarith
      · simp [hvU, haU, hbU]
        exact hcut U hUne hUproper
      · simp [hvU, haU, hbU]
        exact hcut U hUne hUproper
      · simp [hvU, haU, hbU]
        exact hcut U hUne hUproper
    · dsimp only [w']
      have hsumδ : (∑ u : V, ∑ y : V, δ u y) = -2 := by
        dsimp only [δ]
        simp_rw [sum_sub_distrib, sum_edgeInd_total]
        norm_num
      simp_rw [sum_add_distrib, ← mul_sum, hsumδ]
      linarith
    · intro c hcsym hctri
      change objective c (fun u y ↦ w u y + ε * δ u y) ≤ objective c w
      rw [objective_linear']
      have hδsplit : δ = fun u y ↦
          (edgeInd a b u y + (-1 : ℝ) * edgeInd v a u y) +
            (-1 : ℝ) * edgeInd v b u y := by
        funext u y
        dsimp only [δ]
        ring
      have hobjδ : objective c δ = c a b - c v a - c v b := by
        rw [hδsplit, objective_linear', objective_linear',
          objective_edgeInd hcsym, objective_edgeInd hcsym, objective_edgeInd hcsym]
        ring
      rw [hobjδ]
      have htri : c a b ≤ c v a + c v b := by
        have h := hctri a v b
        rw [hcsym a v] at h
        exact h
      nlinarith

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

#print axioms exists_unblocked_split_pair
#print axioms metric_split_step
#print axioms exists_subtourFeasible_of_cuts

end

end FractionalCuts
