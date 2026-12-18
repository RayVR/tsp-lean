import TripleRow
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tight cuts at extreme triple weights

An extreme triple tensor has no nonzero feasible two-sided perturbation.
-/

namespace FractionalCuts

open Finset Set Filter

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def tripleSets (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  univ.powersetCard 3

private def tripleWeight (U : V → V → V → ℝ) (S : Finset V) : ℝ :=
  tripleMass U S / 2

private def perturb (U D : V → V → V → ℝ) (e : ℝ) : V → V → V → ℝ :=
  fun i j l => U i j l + e * D i j l

omit [Fintype V] [DecidableEq V] in
private theorem tripleMass_perturb (U D : V → V → V → ℝ) (e : ℝ)
    (S : Finset V) :
    tripleMass (perturb U D e) S = tripleMass U S + e * tripleMass D S := by
  unfold tripleMass perturb
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
private theorem repeated_entry_zero {U : V → V → V → ℝ}
    (harms : ∀ i j l, U i j l = U i l j)
    (hcenters : ∀ i j l, U i j l = U j i l)
    (hdiag : ∀ i j, U i j j = 0) {i j l : V}
    (h : i = j ∨ i = l ∨ j = l) : U i j l = 0 := by
  rcases h with rfl | rfl | rfl
  · rw [harms, hcenters, hdiag]
  · rw [hcenters, hdiag]
  · exact hdiag _ _

private theorem sum_mem_univ (S : Finset V) (f : V → ℝ) :
    ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem tripleMass_as_full (U : V → V → V → ℝ) (S : Finset V) :
    tripleMass U S =
      ∑ i, ∑ j, ∑ l, if i ∈ S ∧ j ∈ S ∧ l ∈ S then U i j l else 0 := by
  unfold tripleMass
  rw [sum_mem_univ]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [hi, true_and, if_true]
    rw [sum_mem_univ]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S
    · simp only [hj, true_and, if_true]
      rw [sum_mem_univ]
    · simp [hj]
  · simp [hi]

private theorem sum_tripleMass_tripleSets {U : V → V → V → ℝ}
    (harms : ∀ i j l, U i j l = U i l j)
    (hcenters : ∀ i j l, U i j l = U j i l)
    (hdiag : ∀ i j, U i j j = 0) :
    ∑ S ∈ tripleSets V, tripleMass U S = ∑ i, ∑ j, ∑ l, U i j l := by
  classical
  have hterm (i j l : V) :
      ∑ S ∈ tripleSets V, (if i ∈ S ∧ j ∈ S ∧ l ∈ S then U i j l else 0) = U i j l := by
    by_cases hrep : i = j ∨ i = l ∨ j = l
    · have hz := repeated_entry_zero harms hcenters hdiag hrep
      simp [hz]
    · have hij : i ≠ j := fun h => hrep (Or.inl h)
      have hil : i ≠ l := fun h => hrep (Or.inr (Or.inl h))
      have hjl : j ≠ l := fun h => hrep (Or.inr (Or.inr h))
      let T : Finset V := {i, j, l}
      have hTcard : T.card = 3 := by simp [T, hij, hil, hjl]
      have hTmem : T ∈ tripleSets V := by
        simp [tripleSets, Finset.mem_powersetCard, hTcard]
      rw [Finset.sum_eq_single T]
      · simp [T]
      · intro S hS hST
        have hScard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
        by_cases hm : i ∈ S ∧ j ∈ S ∧ l ∈ S
        · have hsub : T ⊆ S := by
            intro x hx
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx | hx | hx
            · rw [hx]
              exact hm.1
            · rw [hx]
              exact hm.2.1
            · rw [hx]
              exact hm.2.2
          have heq : T = S := Finset.eq_of_subset_of_card_le hsub (by omega)
          exact (hST heq.symm).elim
        · simp [hm]
      · intro hT
        exact (hT hTmem).elim
  simp_rw [tripleMass_as_full]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := tripleSets V)]
  simp_rw [hterm]

private def supportTriples (U : V → V → V → ℝ) : Finset (Finset V) :=
  (tripleSets V).filter fun S => 0 < tripleWeight U S

omit [DecidableEq V] in
private theorem tripleWeight_nonneg {U : V → V → V → ℝ}
    (hu : TripleWeights U) (S : Finset V) : 0 ≤ tripleWeight U S := by
  unfold tripleWeight tripleMass
  apply div_nonneg
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => hu.nonneg i j l
  · norm_num

private theorem sum_tripleWeight_support {U : V → V → V → ℝ}
    (hu : TripleWeights U) :
    ∑ S ∈ supportTriples U, tripleWeight U S = Fintype.card V := by
  have hrow (i : V) : ∑ j, ∑ l, U i j l = 2 := by
    simpa only [used] using hu.degree i
  have htotal : ∑ S ∈ tripleSets V, tripleWeight U S = Fintype.card V := by
    unfold tripleWeight
    rw [← Finset.sum_div]
    rw [sum_tripleMass_tripleSets hu.arms hu.centers hu.diag]
    simp_rw [hrow]
    simp
  rw [← htotal]
  unfold supportTriples
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hp : 0 < tripleWeight U S
  · simp [hp]
  · have hz : tripleWeight U S = 0 :=
      le_antisymm (le_of_not_gt hp) (tripleWeight_nonneg hu S)
    simp [hp, hz]

private theorem supportTriples_card_gt {U : V → V → V → ℝ}
    (hn : 5 ≤ Fintype.card V) (hu : TripleWeights U)
    (hloose : ∀ S : Finset V, 3 ≤ S.card → 2 ≤ Sᶜ.card →
      tripleMass U S ≠ 2 * ((S.card : ℝ) - 2)) :
    Fintype.card V < (supportTriples U).card := by
  have hnonempty : (supportTriples U).Nonempty := by
    by_contra hempty
    have hsum := sum_tripleWeight_support hu
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hsum
    simp at hsum
    have hpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (lt_of_lt_of_le (by omega) hn)
    linarith
  have hlt : ∀ S ∈ supportTriples U, tripleWeight U S < 1 := by
    intro S hS
    have hset : S ∈ tripleSets V := (Finset.mem_filter.mp hS).1
    have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hset).2
    have hcomp : 2 ≤ Sᶜ.card := by
      rw [Finset.card_compl, hcard]
      omega
    have hproper : S ≠ univ := by
      intro heq
      rw [heq] at hcomp
      simp at hcomp
    have hsparse := hu.sparse S (by omega) hproper
    have hne := hloose S (by omega) hcomp
    rw [hcard] at hsparse hne
    norm_num at hsparse hne
    have hmass : tripleMass U S < 2 := lt_of_le_of_ne hsparse hne
    unfold tripleWeight
    linarith
  have hsum : ∑ S ∈ supportTriples U, tripleWeight U S <
      ∑ _S ∈ supportTriples U, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hnonempty hlt
  rw [sum_tripleWeight_support hu] at hsum
  simp at hsum
  exact_mod_cast hsum

private def tripleBasis (S : Finset V) (i j l : V) : ℝ :=
  if i ∈ S ∧ j ∈ S ∧ l ∈ S ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l then 1 else 0

omit [Fintype V] in
private theorem tripleBasis_arms (S : Finset V) (i j l : V) :
    tripleBasis S i j l = tripleBasis S i l j := by
  unfold tripleBasis
  apply if_congr
  · constructor
    · rintro ⟨hi, hj, hl, hij, hil, hjl⟩
      exact ⟨hi, hl, hj, hil, hij, hjl.symm⟩
    · rintro ⟨hi, hl, hj, hil, hij, hlj⟩
      exact ⟨hi, hj, hl, hij, hil, hlj.symm⟩
  · rfl
  · rfl

omit [Fintype V] in
private theorem tripleBasis_centers (S : Finset V) (i j l : V) :
    tripleBasis S i j l = tripleBasis S j i l := by
  unfold tripleBasis
  apply if_congr
  · constructor
    · rintro ⟨hi, hj, hl, hij, hil, hjl⟩
      exact ⟨hj, hi, hl, hij.symm, hjl, hil⟩
    · rintro ⟨hj, hi, hl, hji, hjl, hil⟩
      exact ⟨hi, hj, hl, hji.symm, hil, hjl⟩
  · rfl
  · rfl

omit [Fintype V] in
private theorem tripleBasis_diag (S : Finset V) (i j : V) : tripleBasis S i j j = 0 := by
  simp [tripleBasis]

omit [Fintype V] in
private theorem tripleMass_three {U : V → V → V → ℝ}
    (harms : ∀ i j l, U i j l = U i l j)
    (hcenters : ∀ i j l, U i j l = U j i l)
    (hdiag : ∀ i j, U i j j = 0)
    {i j l : V} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    tripleMass U {i, j, l} = 6 * U i j l := by
  have hzero {a b c : V} (h : a = b ∨ a = c ∨ b = c) : U a b c = 0 :=
    repeated_entry_zero harms hcenters hdiag h
  unfold tripleMass
  simp [hij, hil, hjl, harms, hcenters, hdiag, hzero]
  ring

private theorem tripleBasis_degree (S : Finset V) (hS : S.card = 3) (i : V) :
    ∑ j, ∑ l, tripleBasis S i j l = if i ∈ S then 2 else 0 := by
  by_cases hi : i ∈ S
  · have herase : (S.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi, hS]
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp herase
    have hSfull : S = {i, a, b} := by
      rw [← Finset.insert_erase hi, hSab]
    have hia : i ≠ a := by
      intro h
      have haerase : a ∈ S.erase i := by rw [hSab]; simp
      exact (Finset.mem_erase.mp haerase).1 h.symm
    have hib : i ≠ b := by
      intro h
      have hberase : b ∈ S.erase i := by rw [hSab]; simp
      exact (Finset.mem_erase.mp hberase).1 h.symm
    have hinner (j : V) :
        ∑ l ∈ S, tripleBasis S i j l = ∑ l, tripleBasis S i j l := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      have hlout : l ∉ S := by simpa using hl
      simp [tripleBasis, hlout]
    calc
      (∑ j, ∑ l, tripleBasis S i j l) =
          ∑ j ∈ S, ∑ l ∈ S, tripleBasis S i j l := by
        symm
        simp_rw [hinner]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hjout : j ∉ S := by simpa using hj
        simp [tripleBasis, hjout]
      _ = 2 := by
        rw [hSfull]
        simp only [Finset.sum_insert, Finset.sum_singleton, tripleBasis]
        simp [hia, hib, hab, hia.symm, hib.symm, hab.symm]
        let A : Finset V := {x ∈ {i, a, b} |
          (x = i ∨ x = a ∨ x = b) ∧ ¬i = x ∧ ¬a = x}
        let B : Finset V := {x ∈ {i, a, b} |
          (x = i ∨ x = a ∨ x = b) ∧ ¬i = x ∧ ¬b = x}
        change (A.card : ℝ) + B.card = 2
        have hA : A = {b} := by
          ext x
          simp [A, hia, hib, hab, hia.symm, hib.symm, hab.symm]
          aesop
        have hB : B = {a} := by
          ext x
          simp [B, hia, hib, hab, hia.symm, hib.symm, hab.symm]
          aesop
        rw [hA, hB]
        norm_num
      _ = if i ∈ S then 2 else 0 := by simp [hi]
  · simp [tripleBasis, hi]

omit [Fintype V] in
private theorem tripleMass_basis (S T : Finset V) (hS : S.card = 3) (hT : T.card = 3) :
    tripleMass (tripleBasis T) S = if T = S then 6 else 0 := by
  obtain ⟨i, j, l, hij, hil, hjl, rfl⟩ := Finset.card_eq_three.mp hS
  rw [tripleMass_three (tripleBasis_arms T) (tripleBasis_centers T) (tripleBasis_diag T)
    hij hil hjl]
  by_cases heq : T = {i, j, l}
  · simp [heq, tripleBasis, hij, hil, hjl]
  · have hmem : ¬(i ∈ T ∧ j ∈ T ∧ l ∈ T) := by
      intro hm
      have hsub : {i, j, l} ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx | hx
        · simpa [hx] using hm.1
        · simpa [hx] using hm.2.1
        · simpa [hx] using hm.2.2
      have hcard : ({i, j, l} : Finset V).card = 3 := by simp [hij, hil, hjl]
      exact heq (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [if_neg heq]
    unfold tripleBasis
    rw [if_neg]
    · ring
    · intro h
      exact hmem ⟨h.1, h.2.1, h.2.2.1⟩

omit [Fintype V] in
private theorem tripleMass_sum_basis {E : Type} [Fintype E]
    (g : E → ℝ) (S : E → Finset V) (A : Finset V) :
    tripleMass (fun i j l => ∑ e, g e * tripleBasis (S e) i j l) A =
      ∑ e, g e * tripleMass (tripleBasis (S e)) A := by
  classical
  have haux (s : Finset E) :
      tripleMass (fun i j l => ∑ e ∈ s, g e * tripleBasis (S e) i j l) A =
        ∑ e ∈ s, g e * tripleMass (tripleBasis (S e)) A := by
    induction s using Finset.induction_on with
    | empty => simp [tripleMass]
    | @insert e s he ih =>
        simp only [Finset.sum_insert he]
        rw [show (fun i j l => g e * tripleBasis (S e) i j l +
            ∑ x ∈ s, g x * tripleBasis (S x) i j l) =
            perturb (fun i j l => ∑ x ∈ s, g x * tripleBasis (S x) i j l)
              (tripleBasis (S e)) (g e) by
          funext i j l
          simp [perturb, add_comm]]
        rw [tripleMass_perturb, ih]
        ring
  simpa using haux univ

private theorem row_sum_sum_basis {E : Type} [Fintype E]
    (g : E → ℝ) (S : E → Finset V) (i : V) :
    (∑ j, ∑ l, ∑ e, g e * tripleBasis (S e) i j l) =
      ∑ e, g e * ∑ j, ∑ l, tripleBasis (S e) i j l := by
  classical
  have haux (s : Finset E) :
      (∑ j, ∑ l, ∑ e ∈ s, g e * tripleBasis (S e) i j l) =
        ∑ e ∈ s, g e * ∑ j, ∑ l, tripleBasis (S e) i j l := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
        simp only [Finset.sum_insert he]
        simp_rw [Finset.sum_add_distrib]
        rw [show (∑ j, ∑ l, g e * tripleBasis (S e) i j l) =
            g e * ∑ j, ∑ l, tripleBasis (S e) i j l by
          simp_rw [Finset.mul_sum]]
        rw [ih]
  simpa using haux univ

private theorem eventually_forall_fintype {X I : Type} [Fintype I]
    {f : Filter X} {p : I → X → Prop} (h : ∀ i, ∀ᶠ x in f, p i x) :
    ∀ᶠ x in f, ∀ i, p i x := by
  have hall : ∀ i ∈ (univ : Finset I), ∀ᶠ x in f, p i x := fun i _ => h i
  filter_upwards [(Finset.eventually_all univ).mpr hall] with x hx
  intro i
  exact hx i (mem_univ i)

/-- An extreme triple tensor has no supported perturbation that preserves each active constraint. -/
theorem extreme_tripleWeights_perturbation_zero
    {U D : V → V → V → ℝ}
    (hU : U ∈ Set.extremePoints ℝ {W | TripleWeights W})
    (harms : ∀ i j l, D i j l = D i l j)
    (hcenters : ∀ i j l, D i j l = D j i l)
    (hdiag : ∀ i j, D i j j = 0)
    (hdegree : ∀ i, ∑ j, ∑ l, D i j l = 0)
    (hsupport : ∀ i j l, U i j l = 0 → D i j l = 0)
    (htight : ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
      tripleMass U S = 2 * ((S.card : ℝ) - 2) → tripleMass D S = 0) :
    D = 0 := by
  classical
  have hu := hU.1
  have hnear : ∀ᶠ e in nhds (0 : ℝ), TripleWeights (perturb U D e) := by
    have hnonneg : ∀ᶠ e in nhds (0 : ℝ), ∀ i j l, 0 ≤ perturb U D e i j l := by
      apply eventually_forall_fintype
      intro i
      apply eventually_forall_fintype
      intro j
      apply eventually_forall_fintype
      intro l
      by_cases hz : U i j l = 0
      · simp [perturb, hz, hsupport i j l hz]
      · have hpos : 0 < U i j l := lt_of_le_of_ne (hu.nonneg i j l) (Ne.symm hz)
        have hc : ContinuousAt (fun e : ℝ => perturb U D e i j l) 0 := by
          unfold perturb
          fun_prop
        exact (continuousAt_const.eventually_lt hc (by simpa [perturb] using hpos)).mono
          fun e he => he.le
    have hsparse : ∀ᶠ e in nhds (0 : ℝ), ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
        tripleMass (perturb U D e) S ≤ 2 * ((S.card : ℝ) - 2) := by
      apply eventually_forall_fintype
      intro S
      by_cases hcard : 2 ≤ S.card
      · by_cases hproper : S ≠ univ
        · by_cases heq : tripleMass U S = 2 * ((S.card : ℝ) - 2)
          · filter_upwards [] with e
            intro _ _
            rw [tripleMass_perturb, htight S hcard hproper heq, mul_zero, add_zero, heq]
          · have hlt : tripleMass U S < 2 * ((S.card : ℝ) - 2) :=
              lt_of_le_of_ne (hu.sparse S hcard hproper) heq
            have hc : ContinuousAt (fun e : ℝ => tripleMass (perturb U D e) S) 0 := by
              rw [show (fun e : ℝ => tripleMass (perturb U D e) S) =
                  fun e => tripleMass U S + e * tripleMass D S by
                funext e
                exact tripleMass_perturb U D e S]
              fun_prop
            have hlt0 : tripleMass (perturb U D 0) S < 2 * ((S.card : ℝ) - 2) := by
              rw [tripleMass_perturb]
              simpa using hlt
            exact (hc.eventually_lt continuousAt_const hlt0).mono fun e he _ _ => he.le
        · filter_upwards [] with e
          intro _ hp
          exact (hproper hp).elim
      · filter_upwards [] with e
        intro hs _
        exact (hcard hs).elim
    filter_upwards [hnonneg, hsparse] with e hn hs
    refine ⟨hn, ?_, ?_, ?_, ?_, hs⟩
    · intro i j l
      unfold perturb
      rw [hu.arms i j l, harms i j l]
    · intro i j l
      unfold perturb
      rw [hu.centers i j l, hcenters i j l]
    · intro i j
      unfold perturb
      rw [hu.diag i j, hdiag i j]
      ring
    · intro i
      change (∑ j, ∑ l, (U i j l + e * D i j l)) = 2
      calc
        _ = (∑ j, ∑ l, U i j l) + e * ∑ j, ∑ l, D i j l := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = 2 := by rw [hdegree i, mul_zero, add_zero]; simpa only [used] using hu.degree i
  apply Classical.byContradiction
  intro hD
  have hneg : ∀ᶠ e in nhds (0 : ℝ), TripleWeights (perturb U D (-e)) := by
    have hc : ContinuousAt (fun e : ℝ => -e) 0 := continuousAt_id.neg
    have ht : Tendsto (fun e : ℝ => -e) (nhds 0) (nhds 0) := by
      simpa using hc.tendsto
    exact ht.eventually hnear
  have hboth : ∀ᶠ e in nhds (0 : ℝ),
      TripleWeights (perturb U D e) ∧ TripleWeights (perturb U D (-e)) :=
    hnear.and hneg
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hboth
  let e : ℝ := d / 2
  have he : 0 < e := by simp [e, hd]
  have heball : e ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball]
    simp only [dist_zero_right, Real.norm_eq_abs, abs_of_pos he]
    dsimp [e]
    linarith
  have hp := (hball heball).1
  have hm := (hball heball).2
  have hplus_ne : perturb U D e ≠ U := by
    intro heq
    apply hD
    funext i j l
    have hc := congrFun (congrFun (congrFun heq i) j) l
    simp only [perturb] at hc
    simp only [Pi.zero_apply]
    have hmul : e * D i j l = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt he)
  have hminus_ne : perturb U D (-e) ≠ U := by
    intro heq
    apply hD
    funext i j l
    have hc := congrFun (congrFun (congrFun heq i) j) l
    simp only [perturb] at hc
    simp only [Pi.zero_apply]
    have hmul : (-e) * D i j l = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr (ne_of_gt he))
  have hopen : U ∈ openSegment ℝ (perturb U D e) (perturb U D (-e)) := by
    rw [mem_openSegment_iff_div]
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    funext i j l
    norm_num [perturb]
    ring
  have heq := hU.2 hp hm hopen
  exact hplus_ne heq.1

/-- Each extreme triple tensor on five or more vertices has a tight internal cut. -/
theorem extreme_tripleWeights_has_tight_cut
    (hn : 5 ≤ Fintype.card V) {U : V → V → V → ℝ}
    (hU : U ∈ Set.extremePoints ℝ {W | TripleWeights W}) :
    ∃ S : Finset V, 3 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧
      tripleMass U S = 2 * ((S.card : ℝ) - 2) := by
  classical
  by_contra hnone
  push_neg at hnone
  let E := {S // S ∈ supportTriples U}
  let column : E → V → ℝ := fun S i => if i ∈ S.1 then 1 else 0
  have hcard : Fintype.card V < Fintype.card E := by
    simpa [E] using supportTriples_card_gt hn hU.1 hnone
  have hnli : ¬LinearIndependent ℝ column := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at hle
    exact (not_le_of_gt hcard) hle
  obtain ⟨g, hsum, e₀, he₀⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have hcoord (i : V) : ∑ e, g e * column e i = 0 := by
    have hi := congrFun hsum i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hi
  let D : V → V → V → ℝ := fun i j l =>
    ∑ e, g e * tripleBasis e.1 i j l
  have harmsD : ∀ i j l, D i j l = D i l j := by
    intro i j l
    unfold D
    apply Finset.sum_congr rfl
    intro e _
    rw [tripleBasis_arms]
  have hcentersD : ∀ i j l, D i j l = D j i l := by
    intro i j l
    unfold D
    apply Finset.sum_congr rfl
    intro e _
    rw [tripleBasis_centers]
  have hdiagD : ∀ i j, D i j j = 0 := by
    intro i j
    unfold D
    apply Finset.sum_eq_zero
    intro e _
    rw [tripleBasis_diag, mul_zero]
  have hdegreeD : ∀ i, ∑ j, ∑ l, D i j l = 0 := by
    intro i
    rw [show (∑ j, ∑ l, D i j l) =
        ∑ j, ∑ l, ∑ e, g e * tripleBasis e.1 i j l by rfl]
    rw [row_sum_sum_basis]
    rw [show (∑ e : E, g e * ∑ j, ∑ l, tripleBasis e.1 i j l) =
        ∑ e : E, g e * if i ∈ e.1 then 2 else 0 by
      apply Finset.sum_congr rfl
      intro e _
      rw [tripleBasis_degree e.1 (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp e.2).1).2]]
    rw [show (∑ e : E, g e * if i ∈ e.1 then 2 else 0) =
        2 * ∑ e, g e * column e i by
      unfold column
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring]
    rw [hcoord i, mul_zero]
  have hsupportD : ∀ i j l, U i j l = 0 → D i j l = 0 := by
    intro i j l hzero
    unfold D
    apply Finset.sum_eq_zero
    intro e _
    apply mul_eq_zero.mpr
    right
    unfold tripleBasis
    rw [if_neg]
    intro hb
    have hEset : e.1 ∈ tripleSets V := (Finset.mem_filter.mp e.2).1
    have hEcard : e.1.card = 3 := (Finset.mem_powersetCard.mp hEset).2
    have hsub : ({i, j, l} : Finset V) ⊆ e.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · simpa [hx] using hb.1
      · simpa [hx] using hb.2.1
      · simpa [hx] using hb.2.2.1
    have htriple : ({i, j, l} : Finset V).card = 3 := by
      simp [hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
    have heq : {i, j, l} = e.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hpositive : 0 < tripleMass U e.1 := by
      have hp := (Finset.mem_filter.mp e.2).2
      unfold tripleWeight at hp
      linarith
    rw [← heq, tripleMass_three hU.1.arms hU.1.centers hU.1.diag
      hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2, hzero, mul_zero] at hpositive
    exact (lt_irrefl 0 hpositive).elim
  have hDnonzero : D ≠ 0 := by
    intro hDz
    have hmass := congrArg (fun W => tripleMass W e₀.1) hDz
    have hEcard (e : E) : e.1.card = 3 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp e.2).1).2
    have hmassD : tripleMass D e₀.1 = 6 * g e₀ := by
      unfold D
      rw [tripleMass_sum_basis]
      rw [Finset.sum_eq_single e₀]
      · rw [tripleMass_basis e₀.1 e₀.1 (hEcard e₀) (hEcard e₀)]
        simp
        ring
      · intro e _ hne
        rw [tripleMass_basis e₀.1 e.1 (hEcard e₀) (hEcard e), if_neg]
        · ring
        · exact fun he => hne (Subtype.ext he)
      · simp
    change tripleMass D e₀.1 = tripleMass (0 : V → V → V → ℝ) e₀.1 at hmass
    rw [hmassD] at hmass
    have hmass0 : tripleMass (0 : V → V → V → ℝ) e₀.1 = 0 := by
      simp [tripleMass]
    rw [hmass0] at hmass
    have : g e₀ = 0 := by linarith
    exact he₀ this
  have htightD : ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
      tripleMass U S = 2 * ((S.card : ℝ) - 2) → tripleMass D S = 0 := by
    intro S hS hproper htight
    by_cases htwo : S.card = 2
    · unfold tripleMass
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      apply Finset.sum_eq_zero
      intro l hl
      apply repeated_entry_zero harmsD hcentersD hdiagD
      by_cases hij : i = j
      · exact Or.inl hij
      by_cases hil : i = l
      · exact Or.inr (Or.inl hil)
      by_cases hjl : j = l
      · exact Or.inr (Or.inr hjl)
      exfalso
      have hsub : ({i, j, l} : Finset V) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hi
        · exact hj
        · exact hl
      have hthree : ({i, j, l} : Finset V).card = 3 := by
        simp [hij, hil, hjl]
      have := Finset.card_le_card hsub
      omega
    · have hlarge : 3 ≤ S.card := by omega
      have hsmall : Sᶜ.card < 2 := by
        have hnot : ¬2 ≤ Sᶜ.card := fun hc => hnone S hlarge hc htight
        omega
      have hcne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty =>
        hproper (Finset.compl_eq_empty_iff S |>.mp hempty)
      have hccard : Sᶜ.card = 1 := by
        have := Finset.one_le_card.mpr hcne
        omega
      obtain ⟨v, hc⟩ := Finset.card_eq_one.mp hccard
      have hSeq : S = univ.erase v := by
        ext x
        have hx := congrArg (fun T : Finset V => x ∈ T) hc
        simp at hx ⊢
        tauto
      have htotal : tripleMass D univ = 0 := by
        unfold tripleMass
        calc
          (∑ i ∈ univ, ∑ j ∈ univ, ∑ l ∈ univ, D i j l) =
              ∑ i, (∑ j, ∑ l, D i j l) := by simp
          _ = 0 := by simp [hdegreeD]
      have hrow : ∑ j ∈ (univ : Finset V), ∑ l ∈ univ, D v j l = 0 := by
        simpa using hdegreeD v
      have herase := tripleMass_erase harmsD hcentersD hdiagD
        (univ : Finset V) (Finset.mem_univ v)
      rw [htotal, hrow] at herase
      rw [hSeq]
      linarith
  have hzeroD := extreme_tripleWeights_perturbation_zero hU harmsD hcentersD hdiagD
    hdegreeD hsupportD htightD
  exact hDnonzero hzeroD

#print axioms extreme_tripleWeights_perturbation_zero
#print axioms extreme_tripleWeights_has_tight_cut

end

end FractionalCuts
