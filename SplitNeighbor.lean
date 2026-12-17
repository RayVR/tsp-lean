import FractionalCuts

/-!
An excluded vertex has two retained neighbors that satisfy all strict cut bounds together.
-/

namespace FractionalCuts

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem submodularity (x : V → V → ℝ)
    (hsym : ∀ u w, x u w = x w u) (U W : Finset V) :
    cutWeight x U + cutWeight x W =
      cutWeight x (U ∩ W) + cutWeight x (U ∪ W) +
        2 * crossWeight x (U \ W) (W \ U) := by
  have h := posimodularity hsym U Wᶜ
  have h1 : U \ Wᶜ = U ∩ W := by ext; simp
  have h2 : Wᶜ \ U = (U ∪ W)ᶜ := by ext; simp [and_comm]
  have h3 : U ∩ Wᶜ = U \ W := by ext; simp
  have h4 : (U ∪ Wᶜ)ᶜ = W \ U := by ext; simp [and_comm]
  rw [h1, h2, cutWeight_compl hsym, h3, h4, cutWeight_compl hsym] at h
  exact h

/-- Two positive neighbors satisfy all strict retained-cut bounds together. -/
theorem exists_split_neighbors (R : Finset V) (v : V) (x : V → V → ℝ)
    (hvR : v ∉ R) (hcard : 2 ≤ R.card)
    (hsym : ∀ u w, x u w = x w u) (hnonneg : ∀ u w, 0 ≤ x u w)
    (hdegree : ∀ a ∈ R, degree x a = 2)
    (hcut : ∀ S : Finset V, (S ∩ R).Nonempty → (Sᶜ ∩ R).Nonempty →
      2 ≤ cutWeight x S)
    (houtside : ∀ a ∉ R, x v a = 0) (hpositive : ∃ a, 0 < x v a) :
    ∃ a b, a ≠ b ∧ 0 < x v a ∧ 0 < x v b ∧
      ∀ S : Finset V, (S ∩ R).Nonempty → (Sᶜ ∩ R).Nonempty →
        v ∉ S → a ∈ S → b ∈ S → 2 < cutWeight x S := by
  classical
  by_contra hresult
  push_neg at hresult
  let N : Finset V := univ.filter fun a => 0 < x v a
  obtain ⟨a, ha⟩ := hpositive
  have haN : a ∈ N := by simp [N, ha]
  have hNR : N ⊆ R := by
    intro u hu
    by_contra huR
    have hzero := houtside u huR
    have hpos : 0 < x v u := by simpa [N] using hu
    linarith
  have haR : a ∈ R := hNR haN
  have hRone : 1 < R.card := lt_of_lt_of_le (by decide) hcard
  obtain ⟨r, hrR, hra⟩ := exists_ne_of_one_lt_card hRone a
  have hbase_sep : (({a} : Finset V)ᶜ ∩ R).Nonempty := by
    refine ⟨r, mem_inter.mpr ⟨?_, hrR⟩⟩
    simp [hra]
  have hbase_cut : cutWeight x {a} = 2 := hdegree a haR
  have hNpos (b : ↥N) : 0 < x v b.1 := by
    have hb := b.2
    change b.1 ∈ univ.filter (fun u => 0 < x v u) at hb
    exact (mem_filter.mp hb).2
  let C : ↥N → Finset V := fun b =>
    if hba : b.1 = a then {a}
    else Classical.choose (hresult a b.1 (Ne.symm hba) ha (hNpos b))
  have hC (b : ↥N) :
      a ∈ C b ∧ b.1 ∈ C b ∧ v ∉ C b ∧
        (C b ∩ R).Nonempty ∧ ((C b)ᶜ ∩ R).Nonempty ∧ cutWeight x (C b) = 2 := by
    by_cases hba : b.1 = a
    · have hCb : C b = {a} := by simp [C, hba]
      rw [hCb]
      refine ⟨mem_singleton_self a, ?_, ?_, ?_, hbase_sep, hbase_cut⟩
      · simp [hba]
      · intro hva
        have hva' : v = a := mem_singleton.mp hva
        exact hvR (hva' ▸ haR)
      · exact ⟨a, mem_inter.mpr ⟨mem_singleton_self a, haR⟩⟩
    · dsimp only [C]
      rw [dif_neg hba]
      let S := Classical.choose (hresult a b.1 (Ne.symm hba) ha (hNpos b))
      have hS := Classical.choose_spec
        (hresult a b.1 (Ne.symm hba) ha (hNpos b))
      have hle := hS.2.2.2.2.2
      have hge := hcut S hS.1 hS.2.1
      exact ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1, hS.1, hS.2.1,
        le_antisymm hle hge⟩
  let Good : Finset V → Prop := fun U =>
    a ∈ U ∧ v ∉ U ∧ (U ∩ R).Nonempty ∧ (Uᶜ ∩ R).Nonempty ∧ cutWeight x U = 2
  have hcross_nonneg (A B : Finset V) : 0 ≤ crossWeight x A B := by
    unfold crossWeight
    exact sum_nonneg fun u _ => sum_nonneg fun w _ => hnonneg u w
  have hunion {U W : Finset V} (hU : Good U) (hW : Good W) : Good (U ∪ W) := by
    have haUW : a ∈ U ∪ W := mem_union_left W hU.1
    have hvUW : v ∉ U ∪ W := by simp [hU.2.1, hW.2.1]
    have hinter : (U ∩ W ∩ R).Nonempty :=
      ⟨a, mem_inter.mpr ⟨mem_inter.mpr ⟨hU.1, hW.1⟩, haR⟩⟩
    have hcompInter : ((U ∩ W)ᶜ ∩ R).Nonempty := by
      obtain ⟨r, hr⟩ := hU.2.2.2.1
      obtain ⟨hrU, hrR⟩ := mem_inter.mp hr
      exact ⟨r, mem_inter.mpr ⟨by simp [(mem_compl.mp hrU)], hrR⟩⟩
    have hcompUnion : ((U ∪ W)ᶜ ∩ R).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hRsub : R ⊆ U ∪ W := by
        intro r hrR
        by_contra hr
        have : r ∈ (U ∪ W)ᶜ ∩ R := mem_inter.mpr ⟨mem_compl.mpr hr, hrR⟩
        rw [hempty] at this
        exact not_mem_empty r this
      have hdiffU : ((U \ W) ∩ R).Nonempty := by
        obtain ⟨r, hr⟩ := hW.2.2.2.1
        obtain ⟨hrW, hrR⟩ := mem_inter.mp hr
        have hrUW := hRsub hrR
        have hrU : r ∈ U := (mem_union.mp hrUW).resolve_right (mem_compl.mp hrW)
        exact ⟨r, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hrU, mem_compl.mp hrW⟩, hrR⟩⟩
      have hdiffW : ((W \ U) ∩ R).Nonempty := by
        obtain ⟨r, hr⟩ := hU.2.2.2.1
        obtain ⟨hrU, hrR⟩ := mem_inter.mp hr
        have hrUW := hRsub hrR
        have hrW : r ∈ W := (mem_union.mp hrUW).resolve_left (mem_compl.mp hrU)
        exact ⟨r, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hrW, mem_compl.mp hrU⟩, hrR⟩⟩
      have hdiffUcomp : (((U \ W)ᶜ) ∩ R).Nonempty := by
        exact ⟨a, mem_inter.mpr ⟨by simp [hW.1], haR⟩⟩
      have hdiffWcomp : (((W \ U)ᶜ) ∩ R).Nonempty := by
        exact ⟨a, mem_inter.mpr ⟨by simp [hU.1], haR⟩⟩
      have hcutU := hcut (U \ W) hdiffU hdiffUcomp
      have hcutW := hcut (W \ U) hdiffW hdiffWcomp
      have hacross : x a v ≤ crossWeight x (U ∩ W) (U ∪ W)ᶜ := by
        unfold crossWeight
        calc
          x a v ≤ ∑ w ∈ (U ∪ W)ᶜ, x a w :=
            single_le_sum (fun w _ => hnonneg a w) (by simp [hU.2.1, hW.2.1])
          _ ≤ ∑ u ∈ U ∩ W, ∑ w ∈ (U ∪ W)ᶜ, x u w :=
            single_le_sum (fun u _ => sum_nonneg fun w _ => hnonneg u w)
              (mem_inter.mpr ⟨hU.1, hW.1⟩)
      have hposcross : 0 < crossWeight x (U ∩ W) (U ∪ W)ᶜ := by
        rw [hsym a v] at hacross
        linarith
      have hposi := posimodularity hsym U W
      rw [hU.2.2.2.2, hW.2.2.2.2] at hposi
      linarith
    have hcutInter := hcut (U ∩ W) hinter hcompInter
    have hcutUnion := hcut (U ∪ W)
      ⟨a, mem_inter.mpr ⟨haUW, haR⟩⟩ hcompUnion
    have hsubmod := submodularity x hsym U W
    rw [hU.2.2.2.2, hW.2.2.2.2] at hsubmod
    have hnonnegDiff := hcross_nonneg (U \ W) (W \ U)
    refine ⟨haUW, hvUW, ⟨a, mem_inter.mpr ⟨haUW, haR⟩⟩, hcompUnion, ?_⟩
    linarith
  have hGoodC (b : ↥N) : Good (C b) :=
    ⟨(hC b).1, (hC b).2.2.1, (hC b).2.2.2.1, (hC b).2.2.2.2.1,
      (hC b).2.2.2.2.2⟩
  have hGoodUnion : ∀ T : Finset ↥N, T.Nonempty → Good (T.biUnion C) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert b T hb ih =>
        intro _
        by_cases hT : T.Nonempty
        · simpa only [biUnion_insert] using hunion (hGoodC b) (ih hT)
        · rw [not_nonempty_iff_eq_empty.mp hT]
          simpa using hGoodC b
  let U : Finset V := univ.biUnion C
  have hNtype : (univ : Finset ↥N).Nonempty := ⟨⟨a, haN⟩, mem_univ _⟩
  have hU : Good U := hGoodUnion univ hNtype
  have hNU : N ⊆ U := by
    intro u hu
    let b : ↥N := ⟨u, hu⟩
    exact mem_biUnion.mpr ⟨b, mem_univ b, (hC b).2.1⟩
  have hvzero {w : V} (hw : w ∉ U) : x v w = 0 := by
    have hnpos : ¬0 < x v w := by
      intro hp
      exact hw (hNU (by simp [N, hp]))
    exact le_antisymm (le_of_not_gt hnpos) (hnonneg v w)
  let K : Finset V := (insert v U)ᶜ
  have hUcompl : Uᶜ = insert v K := by
    ext w
    simp only [mem_compl, mem_insert, K]
    by_cases hwv : w = v
    · subst w
      simp [hU.2.1]
    · simp [hwv]
  have hvK : v ∉ K := by simp [K]
  have hzeroK : ∑ w ∈ K, x v w = 0 := by
    apply sum_eq_zero
    intro w hw
    exact hvzero fun hwU => (mem_compl.mp hw) (mem_insert_of_mem hwU)
  have hcut_insert :
      cutWeight x U = (∑ u ∈ U, x u v) + cutWeight x (insert v U) := by
    unfold cutWeight crossWeight
    rw [hUcompl]
    simp_rw [sum_insert hvK]
    rw [sum_add_distrib, sum_insert hU.2.1, hzeroK, zero_add]
  have hsum_pos : 0 < ∑ u ∈ U, x u v := by
    have hale : x a v ≤ ∑ u ∈ U, x u v :=
      single_le_sum (fun u _ => hnonneg u v) hU.1
    rw [hsym a v] at hale
    linarith
  have hinsertInter : (insert v U ∩ R).Nonempty :=
    ⟨a, mem_inter.mpr ⟨mem_insert_of_mem hU.1, haR⟩⟩
  have hinsertComp : ((insert v U)ᶜ ∩ R).Nonempty := by
    obtain ⟨r, hr⟩ := hU.2.2.2.1
    obtain ⟨hrU, hrR⟩ := mem_inter.mp hr
    have hrv : r ≠ v := fun hrv => hvR (hrv ▸ hrR)
    exact ⟨r, mem_inter.mpr ⟨mem_compl.mpr (by simp [hrv, mem_compl.mp hrU]), hrR⟩⟩
  have hnew := hcut (insert v U) hinsertInter hinsertComp
  rw [hU.2.2.2.2] at hcut_insert
  linarith

#print axioms exists_split_neighbors

end FractionalCuts
