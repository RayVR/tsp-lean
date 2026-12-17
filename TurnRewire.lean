import TurnBalance

/-!
A local rewire decreases one defect and controls each possible increase.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def rewire (T : V → V → V → ℝ) (v a b c d : V) (t : ℝ)
    (i j k : V) : ℝ :=
  T i j k + if i = v then t * twoOptDelta a c b d j k else 0

private theorem rewire_used {T : V → V → V → ℝ} (v a b c d : V) (t : ℝ)
    (i j : V) : used (rewire T v a b c d t) i j = used T i j := by
  by_cases hi : i = v
  · subst i
    simp only [used, rewire, if_true, sum_add_distrib, ← mul_sum, twoOptDelta,
      sum_sub_distrib]
    rw [sum_edgeInd, sum_edgeInd, sum_edgeInd, sum_edgeInd]
    ring
  · simp [used, rewire, hi]

omit [Fintype V] in
private theorem sum_edgeInd_restrict (D : Finset V) (p q : V) :
    (∑ j ∈ D, ∑ k ∈ D, edgeInd p q j k) =
      2 * (if p ∈ D ∧ q ∈ D then (1 : ℝ) else 0) := by
  unfold edgeInd
  simp_rw [sum_add_distrib]
  rw [sum_ite_pair, sum_ite_pair]
  by_cases hp : p ∈ D <;> by_cases hq : q ∈ D <;> norm_num [hp, hq]

omit [Fintype V] in
private theorem tripleMass_rewire {T : V → V → V → ℝ}
    (v a b c d : V) (t : ℝ) (D : Finset V) :
    tripleMass (rewire T v a b c d t) D = tripleMass T D +
      if v ∈ D then 2 * t *
        ((if a ∈ D ∧ c ∈ D then (1 : ℝ) else 0) +
          (if b ∈ D ∧ d ∈ D then 1 else 0) -
          (if a ∈ D ∧ b ∈ D then 1 else 0) -
          (if c ∈ D ∧ d ∈ D then 1 else 0)) else 0 := by
  have hinner (i : V) :
      (∑ j ∈ D, ∑ k ∈ D,
        if i = v then t * twoOptDelta a c b d j k else 0) =
      if i = v then 2 * t *
        ((if a ∈ D ∧ c ∈ D then (1 : ℝ) else 0) +
          (if b ∈ D ∧ d ∈ D then 1 else 0) -
          (if a ∈ D ∧ b ∈ D then 1 else 0) -
          (if c ∈ D ∧ d ∈ D then 1 else 0)) else 0 := by
    by_cases hi : i = v
    · subst i
      simp only [if_true, ← mul_sum, twoOptDelta, sum_sub_distrib, sum_add_distrib]
      rw [sum_edgeInd_restrict, sum_edgeInd_restrict,
        sum_edgeInd_restrict, sum_edgeInd_restrict]
      ring
    · simp [hi]
  unfold tripleMass rewire
  simp only [sum_add_distrib, hinner]
  by_cases hvD : v ∈ D
  · simp [hvD]
  · simp [hvD]

/-- A positive pair on each side lets a local rewire reduce one defect. -/
theorem exists_rewire {x : V → V → ℝ} {T : V → V → V → ℝ}
    (hx : SubtourFeasible x) (h : Paired x T) (S : Finset V) (v a b c d : V)
    (hv : v ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∉ S) (hd : d ∉ S)
    (hab : 0 < T v a b) (hcd : 0 < T v c d) :
    ∃ U, Paired x U ∧ defect U S < defect T S ∧
      ∀ D : Finset V, defect T D < defect U D →
        2 ≤ (D ∩ S).card ∧ D ∩ S ≠ S ∧ D ∪ S ≠ univ := by
  have habne : a ≠ b := by
    intro heq
    subst b
    rw [h.1.diag] at hab
    linarith
  have hcdne : c ≠ d := by
    intro heq
    subst d
    rw [h.1.diag] at hcd
    linarith
  have hac : a ≠ c := fun heq => hc (heq ▸ ha)
  have had : a ≠ d := fun heq => hd (heq ▸ ha)
  have hbc : b ≠ c := fun heq => hc (heq ▸ hb)
  have hbd : b ≠ d := fun heq => hd (heq ▸ hb)
  have hva : v ≠ a := by
    intro heq
    subst a
    have hused := h.2 v v
    rw [hx.diag_zero] at hused
    have hle : T v v b ≤ used T v v := by
      unfold used
      exact single_le_sum (fun k _ => h.1.nonneg v v k) (mem_univ b)
    linarith
  have hvb : v ≠ b := by
    intro heq
    subst b
    have hpos : 0 < T v v a := by
      rw [h.1.symm v v a]
      exact hab
    have hused := h.2 v v
    rw [hx.diag_zero] at hused
    have hle : T v v a ≤ used T v v := by
      unfold used
      exact single_le_sum (fun k _ => h.1.nonneg v v k) (mem_univ a)
    linarith
  let ε : ℝ := min (T v a b) (T v c d)
  have hεpos : 0 < ε := lt_min hab hcd
  have hεab : ε ≤ T v a b := min_le_left _ _
  have hεcd : ε ≤ T v c d := min_le_right _ _
  let U := rewire T v a b c d ε
  have hpaired : Paired x U := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j k
      by_cases hi : i = v
      · subst i
        by_cases h1 : (j = a ∧ k = b) ∨ (j = b ∧ k = a)
        · have habval : edgeInd a b j k = 1 := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [edgeInd, habne, habne.symm]
          have hcdval : edgeInd c d j k = 0 := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [edgeInd, hac, had, hbc, hbd, hac.symm, had.symm,
                hbc.symm, hbd.symm]
          have hT : T v j k = T v a b := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact h.1.symm _ _ _
          have hdelta : -1 ≤ twoOptDelta a c b d j k := by
            unfold twoOptDelta
            linarith [edgeInd_nonneg a c j k, edgeInd_nonneg b d j k]
          dsimp only [U, rewire]
          rw [if_pos rfl, hT]
          nlinarith
        · by_cases h2 : (j = c ∧ k = d) ∨ (j = d ∧ k = c)
          · have habval : edgeInd a b j k = 0 := by
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp [edgeInd, hac, had, hbc, hbd, hac.symm, had.symm,
                  hbc.symm, hbd.symm]
            have hcdval : edgeInd c d j k = 1 := by
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp [edgeInd, hcdne, hcdne.symm]
            have hT : T v j k = T v c d := by
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact h.1.symm _ _ _
            have hdelta : -1 ≤ twoOptDelta a c b d j k := by
              unfold twoOptDelta
              linarith [edgeInd_nonneg a c j k, edgeInd_nonneg b d j k]
            dsimp only [U, rewire]
            rw [if_pos rfl, hT]
            nlinarith
          · have habval : edgeInd a b j k = 0 := by
              have h1a : ¬(j = a ∧ k = b) := fun hp => h1 (Or.inl hp)
              have h1b : ¬(j = b ∧ k = a) := fun hp => h1 (Or.inr hp)
              simp [edgeInd, h1a, h1b]
            have hcdval : edgeInd c d j k = 0 := by
              have h2a : ¬(j = c ∧ k = d) := fun hp => h2 (Or.inl hp)
              have h2b : ¬(j = d ∧ k = c) := fun hp => h2 (Or.inr hp)
              simp [edgeInd, h2a, h2b]
            have hdelta : 0 ≤ twoOptDelta a c b d j k := by
              unfold twoOptDelta
              linarith [edgeInd_nonneg a c j k, edgeInd_nonneg b d j k]
            dsimp only [U, rewire]
            rw [if_pos rfl]
            nlinarith [h.1.nonneg v j k]
      · dsimp only [U, rewire]
        simpa [hi] using h.1.nonneg i j k
    · intro i j k
      dsimp only [U, rewire]
      rw [h.1.symm i j k]
      by_cases hi : i = v
      · simp only [if_pos hi]
        unfold twoOptDelta
        rw [edgeInd_symm a c, edgeInd_symm b d, edgeInd_symm a b,
          edgeInd_symm c d]
      · simp [hi]
    · intro i j
      dsimp only [U, rewire]
      rw [h.1.diag]
      by_cases hi : i = v
      · simp only [if_pos hi]
        rw [show twoOptDelta a c b d j j = 0 by
          unfold twoOptDelta
          rw [edgeInd_diag_zero hac, edgeInd_diag_zero hbd,
            edgeInd_diag_zero habne, edgeInd_diag_zero hcdne]
          ring]
        ring
      · simp [hi]
    · intro i j
      rw [rewire_used]
      exact h.1.cap i j
    · intro D hD
      exfalso
      simpa [ProtectedCut] using hD.1
    · intro i j
      rw [rewire_used]
      exact h.2 i j
  have hstrict : defect U S < defect T S := by
    have hmass := tripleMass_rewire (T := T) v a b c d ε S
    simp [hv, ha, hb, hc, hd] at hmass
    unfold defect
    linarith
  refine ⟨U, hpaired, hstrict, ?_⟩
  intro D hinc
  have hmassInc : tripleMass T D < tripleMass U D := by
    unfold defect at hinc
    linarith
  have hmass := tripleMass_rewire (T := T) v a b c d ε D
  have hpattern : v ∈ D ∧
      ((a ∈ D ∧ b ∉ D) ∨ (b ∈ D ∧ a ∉ D)) ∧
      ((c ∈ D ∧ d ∉ D) ∨ (d ∈ D ∧ c ∉ D)) := by
    by_cases hvD : v ∈ D <;> by_cases haD : a ∈ D <;> by_cases hbD : b ∈ D <;>
      by_cases hcD : c ∈ D <;> by_cases hdD : d ∈ D <;>
      simp [hvD, haD, hbD, hcD, hdD] at hmass <;> simp_all <;> nlinarith
  rcases hpattern with ⟨hvD, habD, hcdD⟩
  rcases habD with ⟨haD, hbD⟩ | ⟨hbD, haD⟩
  · have hcard : 2 ≤ (D ∩ S).card := by
      rw [← card_pair hva]
      apply card_le_card
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hvD, hv⟩
      · exact mem_inter.mpr ⟨haD, ha⟩
    refine ⟨hcard, ?_, ?_⟩
    · intro heq
      apply hbD
      exact (mem_inter.mp (heq ▸ hb)).1
    · rcases hcdD with ⟨hcD, hdD⟩ | ⟨hdD, hcD⟩
      · intro heq
        rcases mem_union.mp (show d ∈ D ∪ S by rw [heq]; exact mem_univ d) with h | h
        · exact hdD h
        · exact hd h
      · intro heq
        rcases mem_union.mp (show c ∈ D ∪ S by rw [heq]; exact mem_univ c) with h | h
        · exact hcD h
        · exact hc h
  · have hcard : 2 ≤ (D ∩ S).card := by
      rw [← card_pair hvb]
      apply card_le_card
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hvD, hv⟩
      · exact mem_inter.mpr ⟨hbD, hb⟩
    refine ⟨hcard, ?_, ?_⟩
    · intro heq
      apply haD
      exact (mem_inter.mp (heq ▸ ha)).1
    · rcases hcdD with ⟨hcD, hdD⟩ | ⟨hdD, hcD⟩
      · intro heq
        rcases mem_union.mp (show d ∈ D ∪ S by rw [heq]; exact mem_univ d) with h | h
        · exact hdD h
        · exact hd h
      · intro heq
        rcases mem_union.mp (show c ∈ D ∪ S by rw [heq]; exact mem_univ c) with h | h
        · exact hcD h
        · exact hc h

#print axioms exists_rewire

end

end FractionalCuts
