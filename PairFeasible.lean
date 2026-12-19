import RailPair
import ChordFeasible

/-!
# Subtour check for unit edge substitution

The table from `insertPair` connects two feasible subtour points at two unit edges.
Each vertex has degree two, and each nontrivial cut has weight two or more.
-/

namespace ChordLift

open Finset FractionalCuts

noncomputable section

private lemma erase_edge_eq_sub {V : Type} [DecidableEq V] {u v : V} {x : V → V → ℝ}
    (hs : ∀ i j, x i j = x j i) (hne : u ≠ v) (huv : x u v = 1) (i j : V) :
    (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then (0 : ℝ) else x i j) =
      x i j - edgeInd u v i j := by
  by_cases h1 : i = u ∧ j = v
  · rcases h1 with ⟨rfl, rfl⟩
    simp [edgeInd, hne, hne.symm, huv]
  by_cases h2 : i = v ∧ j = u
  · rcases h2 with ⟨rfl, rfl⟩
    simp [edgeInd, hne, hne.symm, hs i j, huv]
  simp [edgeInd, h1, h2]

private lemma row_sum_edgeInd {V : Type} [Fintype V] [DecidableEq V] (u v i : V) :
    (∑ j : V, edgeInd u v i j) =
      (if i = u then (1 : ℝ) else 0) + (if i = v then 1 else 0) := by
  unfold edgeInd
  rw [sum_add_distrib]
  congr 1
  · by_cases h : i = u <;> simp [h]
  · by_cases h : i = v <;> simp [h]

open CutObjectives in
private lemma delta_le_one {α : Type*} [DecidableEq α] (P : Finset α) (p q : α) :
    delta P p q ≤ 1 := by
  unfold delta
  split <;> norm_num

open CutObjectives in
private lemma cutWeight_insertPair {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {u v : V} {a b : W} {x : V → V → ℝ} {z : W → W → ℝ}
    (hx : SubtourFeasible x) (hz : SubtourFeasible z) (huv : x u v = 1) (hab : z a b = 1)
    (U : Finset (V ⊕ W)) :
    cutWeight (insertPair u v a b x
      (fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 0 else z i j)) U =
      cutWeight x (univ.filter fun i : V => Sum.inl i ∈ U) - delta U (.inl u) (.inl v) +
      cutWeight z (univ.filter fun j : W => Sum.inr j ∈ U) - delta U (.inr a) (.inr b) +
      delta U (.inl u) (.inr a) + delta U (.inl v) (.inr b) := by
  have huv_ne : u ≠ v := by
    intro h
    subst h
    linarith [hx.diag_zero u]
  have hab_ne : a ≠ b := by
    intro h
    subst h
    linarith [hz.diag_zero a]
  let z' : W → W → ℝ := fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 0 else z i j
  let y : V ⊕ W → V ⊕ W → ℝ := insertPair u v a b x z'
  let U₁ : Finset V := univ.filter fun i : V => Sum.inl i ∈ U
  let U₂ : Finset W := univ.filter fun j : W => Sum.inr j ∈ U
  have hz'_symm : ∀ i j, z' i j = z' j i := by
    intro i j
    dsimp only [z']
    rw [hz.symm i j]
    simp only [and_comm, or_comm]
  have hy_symm : ∀ p q, y p q = y q p := insertPair_symm hx.symm hz'_symm
  have hdelta_inl (i j : V) : delta U (.inl i) (.inl j) = delta U₁ i j := by
    simp [delta, U₁]
  have hdelta_inr (i j : W) : delta U (.inr i) (.inr j) = delta U₂ i j := by
    simp [delta, U₂]
  have hsplit : (∑ p : V ⊕ W, ∑ q : V ⊕ W, delta U p q * y p q) =
      (∑ i : V, ∑ j : V, delta U (.inl i) (.inl j) * y (.inl i) (.inl j)) +
      (∑ i : V, ∑ j : W, delta U (.inl i) (.inr j) * y (.inl i) (.inr j)) +
      (∑ j : W, ∑ i : V, delta U (.inr j) (.inl i) * y (.inr j) (.inl i)) +
      (∑ i : W, ∑ j : W, delta U (.inr i) (.inr j) * y (.inr i) (.inr j)) := by
    simp only [Fintype.sum_sum_type, sum_add_distrib]
    ring
  have h1 : (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, delta U (.inl i) (.inl j) * y (.inl i) (.inl j)) =
      cutWeight x U₁ - delta U (.inl u) (.inl v) := by
    have hpt (i j : V) : delta U (.inl i) (.inl j) * y (.inl i) (.inl j) =
        delta U₁ i j * x i j - delta U₁ i j * edgeInd u v i j := by
      dsimp only [y, insertPair]
      rw [hdelta_inl i j, erase_edge_eq_sub hx.symm huv_ne huv i j]
      ring
    simp_rw [hpt, sum_sub_distrib]
    have hxU : (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, delta U₁ i j * x i j) = cutWeight x U₁ := by
      simpa [objective] using objective_delta hx.symm U₁
    have huvU : (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, delta U₁ i j * edgeInd u v i j) =
        delta U (.inl u) (.inl v) := by
      rw [hdelta_inl u v]
      simpa [objective] using objective_edgeInd (delta_symm U₁) u v
    linarith
  have h4 : (1 / 2 : ℝ) * (∑ i : W, ∑ j : W, delta U (.inr i) (.inr j) * y (.inr i) (.inr j)) =
      cutWeight z U₂ - delta U (.inr a) (.inr b) := by
    have hpt (i j : W) : delta U (.inr i) (.inr j) * y (.inr i) (.inr j) =
        delta U₂ i j * z i j - delta U₂ i j * edgeInd a b i j := by
      dsimp only [y, insertPair, z']
      rw [hdelta_inr i j, erase_edge_eq_sub hz.symm hab_ne hab i j]
      ring
    simp_rw [hpt, sum_sub_distrib]
    have hzU : (1 / 2 : ℝ) * (∑ i : W, ∑ j : W, delta U₂ i j * z i j) = cutWeight z U₂ := by
      simpa [objective] using objective_delta hz.symm U₂
    have habU : (1 / 2 : ℝ) * (∑ i : W, ∑ j : W, delta U₂ i j * edgeInd a b i j) =
        delta U (.inr a) (.inr b) := by
      rw [hdelta_inr a b]
      simpa [objective] using objective_edgeInd (delta_symm U₂) a b
    linarith
  have h23 : (∑ j : W, ∑ i : V, delta U (.inr j) (.inl i) * y (.inr j) (.inl i)) =
      ∑ i : V, ∑ j : W, delta U (.inl i) (.inr j) * y (.inl i) (.inr j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [delta_symm, hy_symm]
  have h2 : (∑ i : V, ∑ j : W, delta U (.inl i) (.inr j) * y (.inl i) (.inr j)) =
      delta U (.inl u) (.inr a) + delta U (.inl v) (.inr b) := by
    have hpt (i : V) (j : W) : delta U (.inl i) (.inr j) * y (.inl i) (.inr j) =
        (if i = u ∧ j = a then delta U (.inl u) (.inr a) else 0) +
        (if i = v ∧ j = b then delta U (.inl v) (.inr b) else 0) := by
      dsimp only [y, insertPair]
      by_cases h1 : i = u ∧ j = a
      · rcases h1 with ⟨rfl, rfl⟩
        simp [huv_ne, huv]
      by_cases h2 : i = v ∧ j = b
      · rcases h2 with ⟨rfl, rfl⟩
        simp [huv_ne.symm, huv]
      simp [h1, h2]
    simp_rw [hpt, sum_add_distrib]
    have hpair : ∀ (p : V) (q : W) (c : ℝ),
        (∑ i : V, ∑ j : W, if i = p ∧ j = q then c else 0) = c := by
      intro p q c
      have hinner (i : V) : (∑ j : W, if i = p ∧ j = q then c else 0) =
          if i = p then c else 0 := by
        by_cases h : i = p <;> simp [h]
      simp_rw [hinner]
      simp
    rw [hpair u a, hpair v b]
  change cutWeight y U = _
  rw [← objective_delta hy_symm U]
  unfold objective
  rw [hsplit, h23, h2]
  linarith

open CutObjectives in
/-- The table from `insertPair` on two feasible subtour points is subtour feasible. -/
theorem insertPair_feasible {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {u v : V} {a b : W} {x : V → V → ℝ} {z : W → W → ℝ}
    (hx : SubtourFeasible x) (hz : SubtourFeasible z) (huv : x u v = 1) (hab : z a b = 1) :
    SubtourFeasible (insertPair u v a b x
      (fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 0 else z i j)) := by
  have huv_ne : u ≠ v := by
    intro h
    subst h
    linarith [hx.diag_zero u]
  have hab_ne : a ≠ b := by
    intro h
    subst h
    linarith [hz.diag_zero a]
  let z' : W → W → ℝ := fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 0 else z i j
  let y : V ⊕ W → V ⊕ W → ℝ := insertPair u v a b x z'
  have hz'_symm : ∀ i j, z' i j = z' j i := by
    intro i j
    dsimp only [z']
    rw [hz.symm i j]
    simp only [and_comm, or_comm]
  have hy_symm : ∀ p q, y p q = y q p := insertPair_symm hx.symm hz'_symm
  have hy_diag : ∀ p, y p p = 0 := by
    intro p
    cases p with
    | inl i =>
      dsimp only [y, insertPair]
      split_ifs
      · rfl
      · exact hx.diag_zero i
    | inr i =>
      dsimp only [y, insertPair, z']
      split_ifs
      · rfl
      · exact hz.diag_zero i
  refine ⟨hy_symm, hy_diag, ?_, ?_, ?_⟩
  · intro p q
    cases p <;> cases q <;> dsimp only [y, insertPair, z']
    · split_ifs
      · exact le_rfl
      · exact hx.nonneg _ _
    · split_ifs
      · exact hx.nonneg u v
      · exact le_rfl
    · split_ifs
      · exact hx.nonneg u v
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact hz.nonneg _ _
  · apply TightChain.degree_eq_two_of_row_sum hy_diag
    intro p
    cases p with
    | inl i => exact (insertPair_old_degree x z' hx.symm huv_ne a b i).trans (hx.row_sum i)
    | inr j =>
      rw [insertPair_new_degree x z' _ _ hab_ne,huv]
      have hs : (∑ k, z' j k) =
          2 - ((if j = a then (1 : ℝ) else 0) + (if j = b then 1 else 0)) := by
        have hpt (k : W) : z' j k = z j k - edgeInd a b j k :=
          erase_edge_eq_sub hz.symm hab_ne hab j k
        simp_rw [hpt, sum_sub_distrib, hz.row_sum j, row_sum_edgeInd]
      rw [hs]
      by_cases ha : j = a
      · simp [ha,hab_ne]
      simp [ha]
  · intro U hUne hUuniv
    let U₁ : Finset V := univ.filter fun i : V => Sum.inl i ∈ U
    let U₂ : Finset W := univ.filter fun j : W => Sum.inr j ∈ U
    rw [show cutWeight y U = _ from cutWeight_insertPair hx hz huv hab U]
    change 2 ≤ cutWeight x U₁ - delta U (.inl u) (.inl v) +
      cutWeight z U₂ - delta U (.inr a) (.inr b) +
      delta U (.inl u) (.inr a) + delta U (.inl v) (.inr b)
    have hU1_cases : (U₁ = ∅ ∨ U₁ = univ) ∨ (U₁.Nonempty ∧ U₁ ≠ univ) := by
      by_cases hne : U₁.Nonempty
      · by_cases huniv : U₁ = univ
        · exact Or.inl (Or.inr huniv)
        · exact Or.inr ⟨hne, huniv⟩
      · exact Or.inl (Or.inl (not_nonempty_iff_eq_empty.mp hne))
    have hU2_cases : (U₂ = ∅ ∨ U₂ = univ) ∨ (U₂.Nonempty ∧ U₂ ≠ univ) := by
      by_cases hne : U₂.Nonempty
      · by_cases huniv : U₂ = univ
        · exact Or.inl (Or.inr huniv)
        · exact Or.inr ⟨hne, huniv⟩
      · exact Or.inl (Or.inl (not_nonempty_iff_eq_empty.mp hne))
    have hU1_mem : ∀ i : V, U₁ = univ → Sum.inl i ∈ U := fun i h => by
      have hi : i ∈ U₁ := by rw [h]; exact mem_univ i
      exact (mem_filter.mp hi).2
    have hU1_not_mem : ∀ i : V, U₁ = ∅ → Sum.inl i ∉ U := fun i h hi => by
      have : i ∈ U₁ := mem_filter.mpr ⟨mem_univ i, hi⟩
      simp [h] at this
    have hU2_mem : ∀ j : W, U₂ = univ → Sum.inr j ∈ U := fun j h => by
      have hj : j ∈ U₂ := by rw [h]; exact mem_univ j
      exact (mem_filter.mp hj).2
    have hU2_not_mem : ∀ j : W, U₂ = ∅ → Sum.inr j ∉ U := fun j h hj => by
      have : j ∈ U₂ := mem_filter.mpr ⟨mem_univ j, hj⟩
      simp [h] at this
    rcases hU1_cases with h1 | ⟨h1ne, h1univ⟩
    · rcases hU2_cases with h2 | ⟨h2ne, h2univ⟩
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exfalso
          obtain ⟨p, hp⟩ := hUne
          cases p with
          | inl i => exact hU1_not_mem i h1 hp
          | inr j => exact hU2_not_mem j h2 hp
        · have hu := hU1_not_mem u h1
          have hv := hU1_not_mem v h1
          have ha := hU2_mem a h2
          have hb := hU2_mem b h2
          simp [h1, h2, cutWeight, crossWeight, delta, hu, hv, ha, hb]
          norm_num
        · have hu := hU1_mem u h1
          have hv := hU1_mem v h1
          have ha := hU2_not_mem a h2
          have hb := hU2_not_mem b h2
          simp [h1, h2, cutWeight, crossWeight, delta, hu, hv, ha, hb]
          norm_num
        · exfalso
          apply hUuniv
          ext p
          cases p with
          | inl i => simp [hU1_mem i h1]
          | inr j => simp [hU2_mem j h2]
      · have hcut1 : cutWeight x U₁ = 0 := by
          rcases h1 with h1 | h1 <;> simp [h1, cutWeight, crossWeight]
        have huv_eq : decide (Sum.inl u ∈ U) = decide (Sum.inl v ∈ U) := by
          rcases h1 with h1 | h1
          · simp [hU1_not_mem u h1, hU1_not_mem v h1]
          · simp [hU1_mem u h1, hU1_mem v h1]
        have hd_uv : delta U (.inl u) (.inl v) = 0 := by
          simp [delta, huv_eq]
        have hd_vb : delta U (.inl v) (.inr b) = delta U (.inl u) (.inr b) := by
          simp [delta, huv_eq]
        have htri : delta U (.inr a) (.inr b) ≤
            delta U (.inl u) (.inr a) + delta U (.inl v) (.inr b) := by
          rw [hd_vb, delta_symm U (.inl u) (.inr a)]
          exact delta_triangle U (.inr a) (.inl u) (.inr b)
        have hsub := hz.subtour U₂ h2ne h2univ
        linarith
    · rcases hU2_cases with h2 | ⟨h2ne, h2univ⟩
      · have hcut2 : cutWeight z U₂ = 0 := by
          rcases h2 with h2 | h2 <;> simp [h2, cutWeight, crossWeight]
        have hab_eq : decide (Sum.inr a ∈ U) = decide (Sum.inr b ∈ U) := by
          rcases h2 with h2 | h2
          · simp [hU2_not_mem a h2, hU2_not_mem b h2]
          · simp [hU2_mem a h2, hU2_mem b h2]
        have hd_ab : delta U (.inr a) (.inr b) = 0 := by
          simp [delta, hab_eq]
        have hd_vb : delta U (.inl v) (.inr b) = delta U (.inr a) (.inl v) := by
          rw [delta_symm U (.inr a) (.inl v)]
          simp [delta, hab_eq]
        have htri : delta U (.inl u) (.inl v) ≤
            delta U (.inl u) (.inr a) + delta U (.inl v) (.inr b) := by
          rw [hd_vb]
          exact delta_triangle U (.inl u) (.inr a) (.inl v)
        have hsub := hx.subtour U₁ h1ne h1univ
        linarith
      · have hsub1 := hx.subtour U₁ h1ne h1univ
        have hsub2 := hz.subtour U₂ h2ne h2univ
        have hd1 := delta_le_one U (.inl u) (.inl v)
        have hd2 := delta_le_one U (.inr a) (.inr b)
        have hd3 := delta_nonneg U (.inl u) (.inr a)
        have hd4 := delta_nonneg U (.inl v) (.inr b)
        linarith

#print axioms insertPair_feasible

end

end ChordLift
