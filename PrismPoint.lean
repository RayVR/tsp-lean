import CombGap

open scoped BigOperators

namespace PrismPoint

open FractionalCuts Finset

/-- Vertex type with block index `I`, column `Fin 3`, and row `Bool`.
Values `0`, `1`, and `2` denote `A`, `B`, and `C`.
Value `false` denotes red and `true` denotes blue. -/
abbrev V (I : Type*) := I × (Fin 3 × Bool)

section EdgeIndicators

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The indicator in `ℝ` is `1` for different colors and `0` for equal colors. -/
def edgeCut (a b : Bool) : ℝ :=
  if a ≠ b then 1 else 0

/-- Natural indicator with value `1` if two Booleans differ, and `0` if they are equal. -/
def edgeCutNat (a b : Bool) : ℕ :=
  if a ≠ b then 1 else 0

/-- Natural indicator with value `1` if a triple of Booleans is split, and `0` if all three are equal. -/
def triCutNat (a b c : Bool) : ℕ :=
  if a = b ∧ b = c then 0 else 1

/-- The indicator in `ℝ` is `1` for a split triple and `0` for a constant triple. -/
def triCut (a b c : Bool) : ℝ :=
  if a = b ∧ b = c then 0 else 1

/-- Local cut value in `ℕ` for one prism block and its shifted red anchor. -/
def localCutNat (ar br cr ab bb cb cr' : Bool) : ℕ :=
  edgeCutNat ar ab + edgeCutNat br bb + edgeCutNat cr cb +
    triCutNat ab bb cb + triCutNat ar br cr'

/-- Local cut value in `ℝ` for one prism block and its shifted red anchor. -/
def localCut (ar br cr ab bb cb cr' : Bool) : ℝ :=
  edgeCut ar ab + edgeCut br bb + edgeCut cr cb +
    triCut ab bb cb + triCut ar br cr'

omit [Fintype W] [DecidableEq W] in
theorem edgeCut_eq_cast (a b : Bool) : edgeCut a b = (edgeCutNat a b : ℝ) := by
  unfold edgeCut edgeCutNat
  split_ifs <;> simp

omit [Fintype W] [DecidableEq W] in
theorem triCut_eq_cast (a b c : Bool) : triCut a b c = (triCutNat a b c : ℝ) := by
  unfold triCut triCutNat
  split_ifs <;> simp

omit [Fintype W] [DecidableEq W] in
theorem localCut_eq_cast (ar br cr ab bb cb cr' : Bool) :
    localCut ar br cr ab bb cb cr' = (localCutNat ar br cr ab bb cb cr' : ℝ) := by
  simp only [localCut, localCutNat, edgeCut_eq_cast, triCut_eq_cast, Nat.cast_add]

omit [Fintype W] [DecidableEq W] in
theorem triCut_eq_half_sum (a b c : Bool) :
    triCut a b c = (1 / 2 : ℝ) * (edgeCut a b + edgeCut a c + edgeCut b c) := by
  cases a <;> cases b <;> cases c <;> norm_num [triCut, edgeCut]

omit [Fintype W] in
private lemma edgeInd_symm (p q u v : W) : edgeInd p q u v = edgeInd p q v u := by
  unfold edgeInd
  rw [add_comm]
  congr 1 <;> simp [and_comm]

omit [Fintype W] in
private lemma edgeInd_diag_zero {p q : W} (hpq : p ≠ q) (u : W) :
    edgeInd p q u u = 0 := by
  unfold edgeInd
  have h1 : ¬ (u = p ∧ u = q) := fun h => hpq (h.1.symm.trans h.2)
  have h2 : ¬ (u = q ∧ u = p) := fun h => hpq (h.2.symm.trans h.1)
  simp [h1, h2]

omit [Fintype W] in
private lemma edgeInd_nonneg (p q u v : W) : 0 ≤ edgeInd p q u v := by
  unfold edgeInd
  split_ifs <;> norm_num

omit [Fintype W] in
private lemma sum_ite_pair (A B : Finset W) (p q : W) :
    (∑ u ∈ A, ∑ v ∈ B, (if u = p ∧ v = q then (1 : ℝ) else 0)) =
      if p ∈ A ∧ q ∈ B then 1 else 0 := by
  have hinner : ∀ u ∈ A,
      (∑ v ∈ B, (if u = p ∧ v = q then (1 : ℝ) else 0)) =
        if u = p ∧ q ∈ B then 1 else 0 := by
    intro u _
    by_cases hup : u = p
    · subst hup
      simp [Finset.sum_ite_eq']
    · simp [hup]
  rw [Finset.sum_congr rfl hinner]
  by_cases hq : q ∈ B
  · simp [hq, Finset.sum_ite_eq']
  · simp [hq]

/-- Cut weight of one edge indicator across a vertex set `S`. -/
theorem cutWeight_edgeInd (p q : W) (S : Finset W) :
    cutWeight (edgeInd p q) S = edgeCut (decide (p ∈ S)) (decide (q ∈ S)) := by
  unfold cutWeight crossWeight edgeInd edgeCut
  simp_rw [Finset.sum_add_distrib, sum_ite_pair, Finset.mem_compl]
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp [hp, hq]

private lemma degree_edgeInd {p q : W} (hpq : p ≠ q) (v : W) :
    degree (edgeInd p q) v = (if v = p then (1 : ℝ) else 0) + (if v = q then 1 else 0) := by
  unfold degree
  rw [cutWeight_edgeInd]
  unfold edgeCut
  by_cases hvp : v = p
  · subst hvp
    simp [hpq, hpq.symm]
  · by_cases hvq : v = q
    · subst hvq
      simp [hpq, hpq.symm]
    · simp [hvp, hvq, Ne.symm hvp, Ne.symm hvq]

private lemma cutWeight_add (y z : W → W → ℝ) (S : Finset W) :
    cutWeight (fun u v => y u v + z u v) S = cutWeight y S + cutWeight z S := by
  unfold cutWeight crossWeight
  simp_rw [Finset.sum_add_distrib]

private lemma cutWeight_const_mul (c : ℝ) (y : W → W → ℝ) (S : Finset W) :
    cutWeight (fun u v => c * y u v) S = c * cutWeight y S := by
  unfold cutWeight crossWeight
  simp_rw [Finset.mul_sum]

private lemma cutWeight_sum {ι : Type*} (s : Finset ι) (f : ι → W → W → ℝ) (S : Finset W) :
    cutWeight (fun u v => ∑ i ∈ s, f i u v) S = ∑ i ∈ s, cutWeight (f i) S := by
  unfold cutWeight crossWeight
  calc
    ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ i ∈ s, f i u v
        = ∑ u ∈ S, ∑ i ∈ s, ∑ v ∈ Sᶜ, f i u v :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ u ∈ S, ∑ v ∈ Sᶜ, f i u v := Finset.sum_comm

end EdgeIndicators

section PointDefinition

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Contribution of block `i` to the prism point.
This sum contains three vertical edges, three blue edges, and three shifted red edges. -/
noncomputable def blockWeight (σ : Equiv.Perm I) (i : I) (u v : V I) : ℝ :=
  edgeInd (i, (0 : Fin 3), false) (i, (0 : Fin 3), true) u v +
  edgeInd (i, (1 : Fin 3), false) (i, (1 : Fin 3), true) u v +
  edgeInd (i, (2 : Fin 3), false) (i, (2 : Fin 3), true) u v +
  (1 / 2 : ℝ) * edgeInd (i, (0 : Fin 3), true) (i, (1 : Fin 3), true) u v +
  (1 / 2 : ℝ) * edgeInd (i, (0 : Fin 3), true) (i, (2 : Fin 3), true) u v +
  (1 / 2 : ℝ) * edgeInd (i, (1 : Fin 3), true) (i, (2 : Fin 3), true) u v +
  (1 / 2 : ℝ) * edgeInd (i, (0 : Fin 3), false) (i, (1 : Fin 3), false) u v +
  (1 / 2 : ℝ) * edgeInd (i, (0 : Fin 3), false) (σ i, (2 : Fin 3), false) u v +
  (1 / 2 : ℝ) * edgeInd (i, (1 : Fin 3), false) (σ i, (2 : Fin 3), false) u v

/-- Symmetric fractional point in `ℝ` on the shifted prism graph. -/
noncomputable def x (σ : Equiv.Perm I) (u v : V I) : ℝ :=
  ∑ i : I, blockWeight σ i u v

omit [Fintype I] in
theorem blockWeight_symm (σ : Equiv.Perm I) (i : I) (u v : V I) :
    blockWeight σ i u v = blockWeight σ i v u := by
  unfold blockWeight
  simp only [edgeInd_symm]

theorem x_symm (σ : Equiv.Perm I) (u v : V I) : x σ u v = x σ v u := by
  unfold x
  refine Finset.sum_congr rfl fun i _ => blockWeight_symm σ i u v

omit [Fintype I] in
theorem blockWeight_diag_zero (σ : Equiv.Perm I) (i : I) (v : V I) :
    blockWeight σ i v v = 0 := by
  unfold blockWeight
  have h1 : (i, (0 : Fin 3), false) ≠ (i, (0 : Fin 3), true) := by simp
  have h2 : (i, (1 : Fin 3), false) ≠ (i, (1 : Fin 3), true) := by simp
  have h3 : (i, (2 : Fin 3), false) ≠ (i, (2 : Fin 3), true) := by simp
  have h4 : (i, (0 : Fin 3), true) ≠ (i, (1 : Fin 3), true) := by simp
  have h5 : (i, (0 : Fin 3), true) ≠ (i, (2 : Fin 3), true) := by simp
  have h6 : (i, (1 : Fin 3), true) ≠ (i, (2 : Fin 3), true) := by simp
  have h7 : (i, (0 : Fin 3), false) ≠ (i, (1 : Fin 3), false) := by simp
  have h8 : (i, (0 : Fin 3), false) ≠ (σ i, (2 : Fin 3), false) := by
    intro h
    simp at h
  have h9 : (i, (1 : Fin 3), false) ≠ (σ i, (2 : Fin 3), false) := by
    intro h
    simp at h
  rw [edgeInd_diag_zero h1, edgeInd_diag_zero h2, edgeInd_diag_zero h3,
    edgeInd_diag_zero h4, edgeInd_diag_zero h5, edgeInd_diag_zero h6,
    edgeInd_diag_zero h7, edgeInd_diag_zero h8, edgeInd_diag_zero h9]
  ring

theorem x_diag_zero (σ : Equiv.Perm I) (v : V I) : x σ v v = 0 := by
  unfold x
  simp [blockWeight_diag_zero]

omit [Fintype I] in
theorem blockWeight_nonneg (σ : Equiv.Perm I) (i : I) (u v : V I) :
    0 ≤ blockWeight σ i u v := by
  unfold blockWeight
  have h1 := edgeInd_nonneg (i, (0 : Fin 3), false) (i, (0 : Fin 3), true) u v
  have h2 := edgeInd_nonneg (i, (1 : Fin 3), false) (i, (1 : Fin 3), true) u v
  have h3 := edgeInd_nonneg (i, (2 : Fin 3), false) (i, (2 : Fin 3), true) u v
  have h4 := edgeInd_nonneg (i, (0 : Fin 3), true) (i, (1 : Fin 3), true) u v
  have h5 := edgeInd_nonneg (i, (0 : Fin 3), true) (i, (2 : Fin 3), true) u v
  have h6 := edgeInd_nonneg (i, (1 : Fin 3), true) (i, (2 : Fin 3), true) u v
  have h7 := edgeInd_nonneg (i, (0 : Fin 3), false) (i, (1 : Fin 3), false) u v
  have h8 := edgeInd_nonneg (i, (0 : Fin 3), false) (σ i, (2 : Fin 3), false) u v
  have h9 := edgeInd_nonneg (i, (1 : Fin 3), false) (σ i, (2 : Fin 3), false) u v
  linarith

theorem x_nonneg (σ : Equiv.Perm I) (u v : V I) : 0 ≤ x σ u v := by
  unfold x
  exact Finset.sum_nonneg fun i _ => blockWeight_nonneg σ i u v

private lemma sum_edgeInd_same (a b : Fin 3 × Bool) (u v : V I) :
    (∑ i : I, edgeInd (i, a) (i, b) u v) =
      (if u.1 = v.1 ∧ u.2 = a ∧ v.2 = b then (1 : ℝ) else 0) +
      (if u.1 = v.1 ∧ u.2 = b ∧ v.2 = a then 1 else 0) := by
  have hdir : ∀ (p q : Fin 3 × Bool),
      (∑ i : I, if u = (i, p) ∧ v = (i, q) then (1 : ℝ) else 0) =
        if u.1 = v.1 ∧ u.2 = p ∧ v.2 = q then 1 else 0 := by
    intro p q
    rcases u with ⟨i₁, u₂⟩
    rcases v with ⟨i₂, v₂⟩
    by_cases h : i₁ = i₂ ∧ u₂ = p ∧ v₂ = q
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ ((i₁, u₂) = (i, p) ∧ (i₂, v₂) = (i, q)) := by
        rintro ⟨h1, h2⟩
        simp only [Prod.mk.injEq] at h1 h2
        exact h ⟨h1.1.trans h2.1.symm, h1.2, h2.2⟩
      exact if_neg hnot
  unfold edgeInd
  rw [Finset.sum_add_distrib, hdir a b, hdir b a]

private lemma sum_edgeInd_shift (σ : Equiv.Perm I) (a b : Fin 3 × Bool) (u v : V I) :
    (∑ i : I, edgeInd (i, a) (σ i, b) u v) =
      (if v.1 = σ u.1 ∧ u.2 = a ∧ v.2 = b then (1 : ℝ) else 0) +
      (if u.1 = σ v.1 ∧ u.2 = b ∧ v.2 = a then 1 else 0) := by
  rcases u with ⟨i₁, u₂⟩
  rcases v with ⟨i₂, v₂⟩
  unfold edgeInd
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : i₂ = σ i₁ ∧ u₂ = a ∧ v₂ = b
    · rcases h with ⟨h1, rfl, rfl⟩
      rw [Finset.sum_eq_single i₁]
      · simp [h1]
      · intro i _ hi
        simp [Prod.mk.injEq, Ne.symm hi]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ ((i₁, u₂) = (i, a) ∧ (i₂, v₂) = (σ i, b)) := by
        rintro ⟨h1, h2⟩
        simp only [Prod.mk.injEq] at h1 h2
        exact h ⟨h1.1 ▸ h2.1, h1.2, h2.2⟩
      exact if_neg hnot
  · by_cases h : i₁ = σ i₂ ∧ u₂ = b ∧ v₂ = a
    · rcases h with ⟨h1, rfl, rfl⟩
      rw [Finset.sum_eq_single i₂]
      · simp [h1]
      · intro i _ hi
        simp [Prod.mk.injEq, Ne.symm hi]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ ((i₁, u₂) = (σ i, b) ∧ (i₂, v₂) = (i, a)) := by
        rintro ⟨h1, h2⟩
        simp only [Prod.mk.injEq] at h1 h2
        exact h ⟨h2.1 ▸ h1.1, h1.2, h2.2⟩
      exact if_neg hnot

/-- Explicit piecewise formula for the entry `x σ u v`. -/
theorem x_apply (σ : Equiv.Perm I) (u v : V I) :
    x σ u v =
      if u.2.2 ≠ v.2.2 then
        if u.1 = v.1 ∧ u.2.1 = v.2.1 then 1 else 0
      else if u.2.2 = true then
        if u.1 = v.1 ∧ u.2.1 ≠ v.2.1 then 1 / 2 else 0
      else
        if (u.1 = v.1 ∧ ((u.2.1 = 0 ∧ v.2.1 = 1) ∨ (u.2.1 = 1 ∧ v.2.1 = 0))) ∨
           (v.1 = σ u.1 ∧ (u.2.1 = 0 ∨ u.2.1 = 1) ∧ v.2.1 = 2) ∨
           (u.1 = σ v.1 ∧ u.2.1 = 2 ∧ (v.2.1 = 0 ∨ v.2.1 = 1))
        then 1 / 2 else 0 := by
  unfold x blockWeight
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeInd_same, sum_edgeInd_shift]
  rcases u with ⟨i₁, j₁, b₁⟩
  rcases v with ⟨i₂, j₂, b₂⟩
  fin_cases j₁ <;> fin_cases j₂ <;> cases b₁ <;> cases b₂ <;> simp

/-- Each vertical edge has weight `1`. -/
theorem x_vertical (σ : Equiv.Perm I) (i : I) (j : Fin 3) :
    x σ (i, j, false) (i, j, true) = 1 := by
  simp [x_apply]

/-- Each edge of a blue triangle has weight `1 / 2`. -/
theorem x_blue (σ : Equiv.Perm I) (i : I) {j₁ j₂ : Fin 3} (h : j₁ ≠ j₂) :
    x σ (i, j₁, true) (i, j₂, true) = 1 / 2 := by
  simp [x_apply, h]

/-- The red edge between `A_i` and `B_i` has weight `1 / 2`. -/
theorem x_red_ab (σ : Equiv.Perm I) (i : I) :
    x σ (i, (0 : Fin 3), false) (i, (1 : Fin 3), false) = 1 / 2 := by
  simp [x_apply]

/-- The shifted red edge between `A_i` and `C_{σ i}` has weight `1 / 2`. -/
theorem x_red_ac (σ : Equiv.Perm I) (i : I) :
    x σ (i, (0 : Fin 3), false) (σ i, (2 : Fin 3), false) = 1 / 2 := by
  simp [x_apply]

/-- The shifted red edge between `B_i` and `C_{σ i}` has weight `1 / 2`. -/
theorem x_red_bc (σ : Equiv.Perm I) (i : I) :
    x σ (i, (1 : Fin 3), false) (σ i, (2 : Fin 3), false) = 1 / 2 := by
  simp [x_apply]

/-- Cut weight of one block contribution `blockWeight σ i` across `S`. -/
theorem cutWeight_blockWeight (σ : Equiv.Perm I) (i : I) (S : Finset (V I)) :
    cutWeight (blockWeight σ i) S =
      localCut
        (decide ((i, (0 : Fin 3), false) ∈ S))
        (decide ((i, (1 : Fin 3), false) ∈ S))
        (decide ((i, (2 : Fin 3), false) ∈ S))
        (decide ((i, (0 : Fin 3), true) ∈ S))
        (decide ((i, (1 : Fin 3), true) ∈ S))
        (decide ((i, (2 : Fin 3), true) ∈ S))
        (decide ((σ i, (2 : Fin 3), false) ∈ S)) := by
  unfold blockWeight
  simp only [cutWeight_add, cutWeight_const_mul, cutWeight_edgeInd]
  unfold localCut
  rw [triCut_eq_half_sum, triCut_eq_half_sum]
  ring

/-- Generic cut-weight formula as a sum of local block contributions. -/
theorem cutWeight_x (σ : Equiv.Perm I) (S : Finset (V I)) :
    cutWeight (x σ) S =
      ∑ i : I,
        localCut
          (decide ((i, (0 : Fin 3), false) ∈ S))
          (decide ((i, (1 : Fin 3), false) ∈ S))
          (decide ((i, (2 : Fin 3), false) ∈ S))
          (decide ((i, (0 : Fin 3), true) ∈ S))
          (decide ((i, (1 : Fin 3), true) ∈ S))
          (decide ((i, (2 : Fin 3), true) ∈ S))
          (decide ((σ i, (2 : Fin 3), false) ∈ S)) := by
  unfold x
  rw [cutWeight_sum]
  refine Finset.sum_congr rfl fun i _ => cutWeight_blockWeight σ i S

/-- Each vertex of `x σ` has degree `2`. -/
theorem degree_x (σ : Equiv.Perm I) (v : V I) : degree (x σ) v = 2 := by
  have hblock : ∀ i : I,
      degree (blockWeight σ i) v =
        2 * (if v = (i, (0 : Fin 3), false) then (1 : ℝ) else 0) +
        2 * (if v = (i, (1 : Fin 3), false) then 1 else 0) +
        (if v = (i, (2 : Fin 3), false) then 1 else 0) +
        (if v = (σ i, (2 : Fin 3), false) then 1 else 0) +
        2 * (if v = (i, (0 : Fin 3), true) then 1 else 0) +
        2 * (if v = (i, (1 : Fin 3), true) then 1 else 0) +
        2 * (if v = (i, (2 : Fin 3), true) then 1 else 0) := by
    intro i
    unfold degree blockWeight
    simp only [cutWeight_add, cutWeight_const_mul]
    have h1 : (i, (0 : Fin 3), false) ≠ (i, (0 : Fin 3), true) := by simp
    have h2 : (i, (1 : Fin 3), false) ≠ (i, (1 : Fin 3), true) := by simp
    have h3 : (i, (2 : Fin 3), false) ≠ (i, (2 : Fin 3), true) := by simp
    have h4 : (i, (0 : Fin 3), true) ≠ (i, (1 : Fin 3), true) := by simp
    have h5 : (i, (0 : Fin 3), true) ≠ (i, (2 : Fin 3), true) := by simp
    have h6 : (i, (1 : Fin 3), true) ≠ (i, (2 : Fin 3), true) := by simp
    have h7 : (i, (0 : Fin 3), false) ≠ (i, (1 : Fin 3), false) := by simp
    have h8 : (i, (0 : Fin 3), false) ≠ (σ i, (2 : Fin 3), false) := by
      intro h
      simp at h
    have h9 : (i, (1 : Fin 3), false) ≠ (σ i, (2 : Fin 3), false) := by
      intro h
      simp at h
    change degree (edgeInd _ _) v + degree (edgeInd _ _) v + degree (edgeInd _ _) v +
        (1 / 2 : ℝ) * degree (edgeInd _ _) v + (1 / 2 : ℝ) * degree (edgeInd _ _) v +
        (1 / 2 : ℝ) * degree (edgeInd _ _) v + (1 / 2 : ℝ) * degree (edgeInd _ _) v +
        (1 / 2 : ℝ) * degree (edgeInd _ _) v + (1 / 2 : ℝ) * degree (edgeInd _ _) v = _
    rw [degree_edgeInd h1, degree_edgeInd h2, degree_edgeInd h3,
      degree_edgeInd h4, degree_edgeInd h5, degree_edgeInd h6,
      degree_edgeInd h7, degree_edgeInd h8, degree_edgeInd h9]
    ring
  unfold degree x
  rw [cutWeight_sum]
  change ∑ i : I, degree (blockWeight σ i) v = 2
  simp_rw [hblock]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases v with ⟨k, j, b⟩
  have hsigma : (∑ i : I, if (k, j, b) = (σ i, (2 : Fin 3), false) then (1 : ℝ) else 0) =
      if j = 2 ∧ b = false then 1 else 0 := by
    rw [Equiv.sum_comp σ (fun i => if (k, j, b) = (i, (2 : Fin 3), false) then (1 : ℝ) else 0)]
    by_cases hjb : j = 2 ∧ b = false
    · rcases hjb with ⟨rfl, rfl⟩
      simp [Prod.mk.injEq, eq_comm]
    · simp [Prod.mk.injEq, hjb]
  rw [hsigma]
  fin_cases j <;> cases b <;> simp [Prod.mk.injEq, eq_comm]
  norm_num

end PointDefinition

section SubtourProof

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma edgeCutNat_le_localCutNat (ar br cr ab bb cb cr' : Bool) :
    edgeCutNat cr cr' ≤ localCutNat ar br cr ab bb cb cr' := by
  revert ar br cr ab bb cb cr'
  decide

private lemma two_le_localCutNat_of_split (ar br cr ab bb cb : Bool)
    (hsplit : ¬ (ar = cr ∧ br = cr ∧ ab = cr ∧ bb = cr ∧ cb = cr)) :
    2 ≤ localCutNat ar br cr ab bb cb cr := by
  revert ar br cr ab bb cb hsplit
  decide

omit [DecidableEq I] in
/-- A nonconstant Boolean map has a minimum of two changes along a connected permutation. -/
theorem perm_mismatch_ge_two (σ : Equiv.Perm I)
    (hσ : ∀ s : I → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j)
    (f : I → Bool) (hsplit : ∃ a b : I, f a ≠ f b) :
    2 ≤ ∑ i : I, edgeCutNat (f i) (f (σ i)) := by
  have hbal :
      (∑ i : I, if f i = true then (1 : ℕ) else 0) =
        ∑ i : I, if f (σ i) = true then (1 : ℕ) else 0 :=
    (Equiv.sum_comp σ (fun i => if f i = true then (1 : ℕ) else 0)).symm
  have h1 :
      (∑ i : I, if f i = true then (1 : ℕ) else 0) =
        (∑ i : I, if f i = true ∧ f (σ i) = true then (1 : ℕ) else 0) +
          ∑ i : I, if f i = true ∧ f (σ i) = false then (1 : ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases f i <;> cases f (σ i) <;> simp
  have h2 :
      (∑ i : I, if f (σ i) = true then (1 : ℕ) else 0) =
        (∑ i : I, if f i = true ∧ f (σ i) = true then (1 : ℕ) else 0) +
          ∑ i : I, if f i = false ∧ f (σ i) = true then (1 : ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases f i <;> cases f (σ i) <;> simp
  have hsum :
      (∑ i : I, edgeCutNat (f i) (f (σ i))) =
        (∑ i : I, if f i = true ∧ f (σ i) = false then (1 : ℕ) else 0) +
          ∑ i : I, if f i = false ∧ f (σ i) = true then (1 : ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases f i <;> cases f (σ i) <;> simp [edgeCutNat]
  have hne : ∑ i : I, edgeCutNat (f i) (f (σ i)) ≠ 0 := by
    intro hzero
    have hinv : ∀ i : I, f (σ i) = f i := by
      intro i
      have hi : edgeCutNat (f i) (f (σ i)) = 0 :=
        (Finset.sum_eq_zero_iff.mp hzero) i (Finset.mem_univ i)
      unfold edgeCutNat at hi
      by_contra hneq
      have hneq' : f i ≠ f (σ i) := Ne.symm hneq
      simp [hneq'] at hi
    rcases hsplit with ⟨a, b, hab⟩
    exact hab (hσ f hinv a b)
  omega

/-- The cut weight of `x σ` is `2` or more for each nontrivial cut. -/
theorem subtour_x (σ : Equiv.Perm I)
    (hσ : ∀ s : I → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j)
    (S : Finset (V I)) (hS : S.Nonempty) (hSu : S ≠ Finset.univ) :
    2 ≤ cutWeight (x σ) S := by
  let m : V I → Bool := fun v => decide (v ∈ S)
  let anchor : I → Bool := fun i => m (i, (2 : Fin 3), false)
  rw [cutWeight_x]
  have hcast :
      (∑ i : I,
        localCut
          (m (i, (0 : Fin 3), false)) (m (i, (1 : Fin 3), false)) (m (i, (2 : Fin 3), false))
          (m (i, (0 : Fin 3), true)) (m (i, (1 : Fin 3), true)) (m (i, (2 : Fin 3), true))
          (m (σ i, (2 : Fin 3), false))) =
        ((∑ i : I,
          localCutNat
            (m (i, (0 : Fin 3), false)) (m (i, (1 : Fin 3), false)) (m (i, (2 : Fin 3), false))
            (m (i, (0 : Fin 3), true)) (m (i, (1 : Fin 3), true)) (m (i, (2 : Fin 3), true))
            (m (σ i, (2 : Fin 3), false)) : ℕ) : ℝ) := by
    simp only [localCut_eq_cast, Nat.cast_sum]
  change (2 : ℝ) ≤
    ∑ i : I,
      localCut
        (m (i, (0 : Fin 3), false)) (m (i, (1 : Fin 3), false)) (m (i, (2 : Fin 3), false))
        (m (i, (0 : Fin 3), true)) (m (i, (1 : Fin 3), true)) (m (i, (2 : Fin 3), true))
        (m (σ i, (2 : Fin 3), false))
  rw [hcast]
  suffices hnat :
      2 ≤ ∑ i : I,
        localCutNat
          (m (i, (0 : Fin 3), false)) (m (i, (1 : Fin 3), false)) (m (i, (2 : Fin 3), false))
          (m (i, (0 : Fin 3), true)) (m (i, (1 : Fin 3), true)) (m (i, (2 : Fin 3), true))
          (m (σ i, (2 : Fin 3), false)) by
    exact_mod_cast hnat
  by_cases hconst : ∀ i j : I, anchor i = anchor j
  · rcases hS with ⟨u, hu⟩
    have hnot : ∃ v : V I, v ∉ S := by
      by_contra hall
      push_neg at hall
      apply hSu
      ext w
      simp [hall w]
    rcases hnot with ⟨v, hv⟩
    have hdiff : ∃ k : I, ∃ j : Fin 3, ∃ b : Bool, m (k, j, b) ≠ anchor k := by
      rcases u with ⟨i₁, j₁, b₁⟩
      rcases v with ⟨i₂, j₂, b₂⟩
      by_cases h1 : m (i₁, j₁, b₁) = anchor i₁
      · refine ⟨i₂, j₂, b₂, fun h2 => ?_⟩
        have huT : m (i₁, j₁, b₁) = true := by simp [m, hu]
        have hvF : m (i₂, j₂, b₂) = false := by simp [m, hv]
        have heq := huT.symm.trans (h1.trans ((hconst i₁ i₂).trans (h2.symm.trans hvF)))
        exact Bool.noConfusion heq
      · exact ⟨i₁, j₁, b₁, h1⟩
    rcases hdiff with ⟨k, j, b, hkj⟩
    have hsplit : ¬ (m (k, (0 : Fin 3), false) = anchor k ∧
        m (k, (1 : Fin 3), false) = anchor k ∧
        m (k, (0 : Fin 3), true) = anchor k ∧
        m (k, (1 : Fin 3), true) = anchor k ∧
        m (k, (2 : Fin 3), true) = anchor k) := by
      intro hall
      fin_cases j <;> cases b <;> simp_all [anchor]
    have hloc :
        2 ≤ localCutNat
          (m (k, (0 : Fin 3), false)) (m (k, (1 : Fin 3), false)) (m (k, (2 : Fin 3), false))
          (m (k, (0 : Fin 3), true)) (m (k, (1 : Fin 3), true)) (m (k, (2 : Fin 3), true))
          (m (σ k, (2 : Fin 3), false)) := by
      have hsame : m (σ k, (2 : Fin 3), false) = m (k, (2 : Fin 3), false) := hconst (σ k) k
      rw [hsame]
      exact two_le_localCutNat_of_split _ _ _ _ _ _ hsplit
    exact hloc.trans (Finset.single_le_sum (f := fun i : I =>
      localCutNat
        (m (i, (0 : Fin 3), false)) (m (i, (1 : Fin 3), false)) (m (i, (2 : Fin 3), false))
        (m (i, (0 : Fin 3), true)) (m (i, (1 : Fin 3), true)) (m (i, (2 : Fin 3), true))
        (m (σ i, (2 : Fin 3), false))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  · push_neg at hconst
    have hperm := perm_mismatch_ge_two σ hσ anchor hconst
    refine hperm.trans (Finset.sum_le_sum fun i _ => ?_)
    exact edgeCutNat_le_localCutNat _ _ _ _ _ _ _

/-- The shifted prism point `x σ` obeys all Held-Karp subtour constraints. -/
theorem subtourFeasible (σ : Equiv.Perm I)
    (hσ : ∀ s : I → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j) :
    SubtourFeasible (x σ) :=
  ⟨x_symm σ, x_diag_zero σ, x_nonneg σ, degree_x σ, subtour_x σ hσ⟩

end SubtourProof

section TightnessTargets

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Single vertical column `{(i, j, false), (i, j, true)}`. -/
def column (i : I) (j : Fin 3) : Finset (V I) :=
  Finset.univ.filter fun v => v.1 = i ∧ v.2.1 = j

/-- Union of columns `A_i` and `B_i` in block `i`. -/
def abColumns (i : I) : Finset (V I) :=
  Finset.univ.filter fun v => v.1 = i ∧ (v.2.1 = 0 ∨ v.2.1 = 1)

/-- Blue handle of block `i` with all vertices `(i, j, true)`. -/
def blueHandle (i : I) : Finset (V I) :=
  Finset.univ.filter fun v => v.1 = i ∧ v.2.2 = true

/-- Union of all six vertices in each block indexed by `T`. -/
def blockUnion (T : Finset I) : Finset (V I) :=
  Finset.univ.filter fun v => v.1 ∈ T

@[simp] theorem mem_column {i : I} {j : Fin 3} {v : V I} :
    v ∈ column i j ↔ v.1 = i ∧ v.2.1 = j := by
  simp [column]

@[simp] theorem mem_abColumns {i : I} {v : V I} :
    v ∈ abColumns i ↔ v.1 = i ∧ (v.2.1 = 0 ∨ v.2.1 = 1) := by
  simp [abColumns]

@[simp] theorem mem_blueHandle {i : I} {v : V I} :
    v ∈ blueHandle i ↔ v.1 = i ∧ v.2.2 = true := by
  simp [blueHandle]

@[simp] theorem mem_blockUnion {T : Finset I} {v : V I} :
    v ∈ blockUnion T ↔ v.1 ∈ T := by
  simp [blockUnion]

theorem abColumns_eq_union (i : I) : abColumns i = column i 0 ∪ column i 1 := by
  ext v
  simp [and_or_left]

/-- The cut weight of each vertical column is `2`. -/
theorem cutWeight_column (σ : Equiv.Perm I) (i : I) (j : Fin 3) :
    cutWeight (x σ) (column i j) = 2 := by
  rw [cutWeight_x]
  fin_cases j
  · calc
      _ = ∑ k : I, if k = i then (2 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i <;> simp [localCut, edgeCut, triCut, hk]
        norm_num
      _ = 2 := by simp
  · calc
      _ = ∑ k : I, if k = i then (2 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i <;> simp [localCut, edgeCut, triCut, hk]
        norm_num
      _ = 2 := by simp
  · calc
      _ = ∑ k : I, ((if k = i then (1 : ℝ) else 0) + (if σ k = i then 1 else 0)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i <;> by_cases hsk : σ k = i <;>
          simp [localCut, edgeCut, triCut, hk, hsk]
      _ = (∑ k : I, if k = i then (1 : ℝ) else 0) + ∑ k : I, if σ k = i then (1 : ℝ) else 0 :=
        Finset.sum_add_distrib
      _ = 1 + 1 := by
        congr 1
        · simp
        · rw [Equiv.sum_comp σ (fun k => if k = i then (1 : ℝ) else 0)]
          simp
      _ = 2 := by norm_num

/-- Each vertical column is a tight cut of `x σ`. -/
theorem isTightCut_column (σ : Equiv.Perm I) (i : I) (j : Fin 3) :
    IsTightCut (x σ) (column i j) := by
  refine ⟨⟨(i, j, false), by simp⟩, ?_, cutWeight_column σ i j⟩
  intro h
  have hmem : (i, j + 1, false) ∈ column i j := by
    rw [h]
    exact Finset.mem_univ _
  have hne : j + 1 ≠ j := by fin_cases j <;> decide
  exact hne (mem_column.mp hmem).2

/-- The cut weight for the union of columns `A_i` and `B_i` is `2`. -/
theorem cutWeight_abColumns (σ : Equiv.Perm I) (i : I) :
    cutWeight (x σ) (abColumns i) = 2 := by
  rw [cutWeight_x]
  calc
    _ = ∑ k : I, if k = i then (2 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i <;> simp [localCut, edgeCut, triCut, hk]
      norm_num
    _ = 2 := by simp

/-- The union of columns `A_i` and `B_i` is a tight cut of `x σ`. -/
theorem isTightCut_abColumns (σ : Equiv.Perm I) (i : I) :
    IsTightCut (x σ) (abColumns i) := by
  refine ⟨⟨(i, (0 : Fin 3), false), by simp⟩, ?_, cutWeight_abColumns σ i⟩
  intro h
  have hmem : (i, (2 : Fin 3), false) ∈ abColumns i := by
    rw [h]
    exact Finset.mem_univ _
  simp at hmem

/-- The cut weight of the blue handle in block `i` is `3`. -/
theorem cutWeight_blueHandle (σ : Equiv.Perm I) (i : I) :
    cutWeight (x σ) (blueHandle i) = 3 := by
  rw [cutWeight_x]
  calc
    _ = ∑ k : I, if k = i then (3 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i <;> simp [localCut, edgeCut, triCut, hk]
      norm_num
    _ = 3 := by simp

/-- The cut weight of the blocks in `T` equals the number of boundary steps. -/
theorem cutWeight_blockUnion (σ : Equiv.Perm I) (T : Finset I) :
    cutWeight (x σ) (blockUnion T) =
      ∑ i : I, if decide (i ∈ T) ≠ decide (σ i ∈ T) then (1 : ℝ) else 0 := by
  rw [cutWeight_x]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;> by_cases hsi : σ i ∈ T <;>
    simp [localCut, edgeCut, triCut, hi, hsi]

end TightnessTargets

#print axioms x_apply
#print axioms cutWeight_x
#print axioms degree_x
#print axioms perm_mismatch_ge_two
#print axioms subtour_x
#print axioms subtourFeasible
#print axioms cutWeight_column
#print axioms isTightCut_column
#print axioms cutWeight_abColumns
#print axioms isTightCut_abColumns
#print axioms cutWeight_blueHandle
#print axioms cutWeight_blockUnion

end PrismPoint
