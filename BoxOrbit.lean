import EqualityOrbit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped BigOperators Matrix

namespace BoxOrbit

section DualBound

variable {m n : Type*}

/-- The unit coordinate box `[0, 1]^n`. -/
def unitBox (n : Type*) : Set (n → ℝ) :=
  { x | ∀ j, 0 ≤ x j ∧ x j ≤ 1 }

/-- The feasible set of the box linear program with equality constraints. -/
def boxFeasible [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  { x | A *ᵥ x = b ∧ x ∈ unitBox n }

/-- The Lagrangian dual lower bound `L(y) = ∑ j, min 0 (c + Aᵀ y)_j - b ⬝ᵥ y`. -/
def dualBound [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (y : m → ℝ) : ℝ :=
  (∑ j, min 0 (EqualityOrbit.reweight A c y j)) - b ⬝ᵥ y

private lemma min_zero_eq_neg_max_neg (a : ℝ) : min 0 a = -max (-a) 0 := by
  rcases le_total a 0 with h | h
  · rw [min_eq_right h, max_eq_left (by linarith only [h] : 0 ≤ -a), neg_neg]
  · rw [min_eq_left h, max_eq_right (by linarith only [h] : -a ≤ 0), neg_zero]

private lemma boxSlack_nonneg [Fintype n] (r x : n → ℝ) (hx : x ∈ unitBox n) :
    0 ≤ EqualityOrbit.boxSlack r x := by
  unfold EqualityOrbit.boxSlack
  refine Finset.sum_nonneg fun j _ => ?_
  exact add_nonneg (mul_nonneg (le_max_right (r j) 0) (hx j).1)
    (mul_nonneg (le_max_right (-r j) 0) (sub_nonneg.mpr (hx j).2))

/-- On each solution of `A *ᵥ x = b`, the duality gap equals `boxSlack`. -/
theorem sub_dualBound_eq_boxSlack [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (y : m → ℝ)
    {x : n → ℝ} (hx : A *ᵥ x = b) :
    c ⬝ᵥ x - dualBound A b c y = EqualityOrbit.boxSlack (EqualityOrbit.reweight A c y) x := by
  have hrew := EqualityOrbit.obj_reweight A b c y x hx
  have hslack := EqualityOrbit.dotProduct_eq_boxSlack_sub (EqualityOrbit.reweight A c y) x
  have hsum :
      (∑ j, min 0 (EqualityOrbit.reweight A c y j)) =
        -(∑ j, max (-EqualityOrbit.reweight A c y j) 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact min_zero_eq_neg_max_neg _
  have hcomm : b ⬝ᵥ y = y ⬝ᵥ b := dotProduct_comm b y
  unfold dualBound
  rw [hsum, hcomm]
  linarith only [hrew, hslack]

/-- Weak duality: `dualBound A b c y` is a lower bound on `c ⬝ᵥ x` on `boxFeasible A b`. -/
theorem dualBound_le [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (y : m → ℝ)
    {x : n → ℝ} (hx : x ∈ boxFeasible A b) :
    dualBound A b c y ≤ c ⬝ᵥ x := by
  have hgap := sub_dualBound_eq_boxSlack A b c y hx.1
  have hnn := boxSlack_nonneg (EqualityOrbit.reweight A c y) x hx.2
  linarith only [hgap, hnn]

private lemma isCompact_unitBox [Fintype n] : IsCompact (unitBox n) := by
  have hset : unitBox n = Set.pi Set.univ (fun _ : n => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitBox, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
  rw [hset]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma convex_unitBox : Convex ℝ (unitBox n) := by
  intro x hx y hy a b ha hb hab j
  have hx0 := (hx j).1
  have hx1 := (hx j).2
  have hy0 := (hy j).1
  have hy1 := (hy j).2
  constructor
  · exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  · calc
      a * x j + b * y j ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
      _ = 1 := by linarith only [hab]

/-- The feasible set `boxFeasible A b` is compact. -/
theorem isCompact_boxFeasible [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    IsCompact (boxFeasible A b) := by
  have hclosed : IsClosed { x : n → ℝ | A *ᵥ x = b } := by
    have hcont : Continuous (fun x : n → ℝ => A *ᵥ x) :=
      (Matrix.mulVecLin A).continuous_of_finiteDimensional
    exact isClosed_eq hcont continuous_const
  exact isCompact_unitBox.inter_left hclosed

/-- Each nonempty box linear program has a minimum. -/
theorem exists_isOpt_boxFeasible [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hne : (boxFeasible A b).Nonempty) :
    ∃ x : n → ℝ, EqualityOrbit.IsOpt (boxFeasible A b) c x := by
  have hcont : Continuous (fun x : n → ℝ => c ⬝ᵥ x) := by
    unfold dotProduct
    exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)
  obtain ⟨x, hx_mem, hx_min⟩ :=
    (isCompact_boxFeasible A b).exists_isMinOn hne hcont.continuousOn
  exact ⟨x, hx_mem, fun x' hx' => hx_min hx'⟩

end DualBound

section StrictThreshold

variable {m n : Type*}

private lemma exists_box_min_dot [Fintype n] (r : n → ℝ) :
    ∃ x ∈ unitBox n, r ⬝ᵥ x = ∑ j, min 0 (r j) := by
  classical
  refine ⟨fun j => if r j < 0 then 1 else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> constructor <;> norm_num
  · unfold dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    split_ifs with h
    · rw [mul_one, min_eq_right h.le]
    · rw [mul_zero, min_eq_left (not_lt.mp h)]

private lemma min_sum_le_dot [Fintype n] (r : n → ℝ) {x : n → ℝ} (hx : x ∈ unitBox n) :
    (∑ j, min 0 (r j)) ≤ r ⬝ᵥ x := by
  unfold dotProduct
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_total (r j) 0 with h | h
  · rw [min_eq_right h]
    nlinarith [(hx j).2]
  · rw [min_eq_left h]
    exact mul_nonneg h (hx j).1

/-- A dual witness gives a bound above `t` if and only if each feasible point has an objective value above `t`. -/
theorem exists_dualBound_gt_iff [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (t : ℝ) :
    (∃ y : m → ℝ, t < dualBound A b c y) ↔ ∀ x ∈ boxFeasible A b, t < c ⬝ᵥ x := by
  classical
  constructor
  · rintro ⟨y, hy⟩ x hx
    exact lt_of_lt_of_le hy (dualBound_le A b c y hx)
  · intro hstrict
    let Φ : (n → ℝ) →ₗ[ℝ] (m → ℝ) × ℝ :=
      LinearMap.prod (Matrix.mulVecLin A)
        { toFun := fun x => c ⬝ᵥ x
          map_add' := fun x₁ x₂ => dotProduct_add c x₁ x₂
          map_smul' := fun a x => by simp [dotProduct_smul] }
    have hΦ_cont : Continuous Φ := Φ.continuous_of_finiteDimensional
    let S : Set ((m → ℝ) × ℝ) := Φ '' unitBox n
    let R : Set ((m → ℝ) × ℝ) := { p | p.1 = b ∧ p.2 ≤ t }
    have hS_conv : Convex ℝ S := convex_unitBox.linear_image Φ
    have hS_comp : IsCompact S := isCompact_unitBox.image hΦ_cont
    have hR_conv : Convex ℝ R := by
      intro p hp q hq a₁ a₂ ha₁ ha₂ hab
      refine ⟨?_, ?_⟩
      · simp only [Prod.smul_fst, Prod.fst_add, hp.1, hq.1, ← add_smul, hab, one_smul]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        calc
          a₁ * p.2 + a₂ * q.2 ≤ a₁ * t + a₂ * t :=
            add_le_add (mul_le_mul_of_nonneg_left hp.2 ha₁) (mul_le_mul_of_nonneg_left hq.2 ha₂)
          _ = t := by rw [← add_mul, hab, one_mul]
    have hR_closed : IsClosed R :=
      (isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le continuous_snd continuous_const)
    have hdisj : Disjoint R S := by
      rw [Set.disjoint_left]
      rintro p hp ⟨x, hx_box, rfl⟩
      have hx_feas : x ∈ boxFeasible A b := ⟨hp.1, hx_box⟩
      have hlt : t < c ⬝ᵥ x := hstrict x hx_feas
      have hle : c ⬝ᵥ x ≤ t := hp.2
      linarith only [hlt, hle]
    obtain ⟨f, u, v, hR_lt, huv, hS_gt⟩ :=
      geometric_hahn_banach_closed_compact hR_conv hR_closed hS_conv hS_comp hdisj
    let η : m → ℝ := fun k => f (Pi.single k (1 : ℝ), 0)
    let α : ℝ := f (0, 1)
    have hf_eval : ∀ (w : m → ℝ) (τ : ℝ), f (w, τ) = w ⬝ᵥ η + α * τ := by
      intro w τ
      have hdecomp :
          (w, τ) = (∑ k : m, w k • ((Pi.single k (1 : ℝ) : m → ℝ), (0 : ℝ))) + τ • ((0 : m → ℝ), (1 : ℝ)) := by
        ext k
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_smul, smul_eq_mul]
      congr 1
      · unfold dotProduct
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul]
      · dsimp only [α]
        ring
    have hα_nonneg : 0 ≤ α := by
      rcases lt_or_ge α 0 with hα_lt | hα_ge
      · exfalso
        let τ : ℝ := min t ((u - b ⬝ᵥ η) / α - 1)
        have hτ_mem : (b, τ) ∈ R := ⟨rfl, min_le_left _ _⟩
        have hlt : f (b, τ) < u := hR_lt (b, τ) hτ_mem
        rw [hf_eval] at hlt
        have hτ_le : τ ≤ (u - b ⬝ᵥ η) / α - 1 := min_le_right _ _
        have hmul : α * ((u - b ⬝ᵥ η) / α - 1) ≤ α * τ :=
          mul_le_mul_of_nonpos_left hτ_le hα_lt.le
        have hsimp : α * ((u - b ⬝ᵥ η) / α - 1) = u - b ⬝ᵥ η - α := by
          field_simp [hα_lt.ne]
        linarith only [hlt, hmul, hsimp, hα_lt]
      · exact hα_ge
    rcases eq_or_lt_of_le hα_nonneg with hα_zero | hα_pos
    · have hα_eq : α = 0 := hα_zero.symm
      have hb_lt : b ⬝ᵥ η < u := by
        have h := hR_lt (b, t) ⟨rfl, le_rfl⟩
        rw [hf_eval, hα_eq, zero_mul, add_zero] at h
        exact h
      have hδ_pos : 0 < v - u := sub_pos.mpr huv
      let cmin : ℝ := ∑ j, min 0 (c j)
      let M : ℝ := max 1 ((t - cmin + 1) / (v - u))
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let y : m → ℝ := M • η
      obtain ⟨x, hx_box, hx_min⟩ := exists_box_min_dot (EqualityOrbit.reweight A c y)
      refine ⟨y, ?_⟩
      have hAx_gt : v < (A *ᵥ x) ⬝ᵥ η := by
        have h := hS_gt (Φ x) ⟨x, hx_box, rfl⟩
        change v < f (A *ᵥ x, c ⬝ᵥ x) at h
        rw [hf_eval, hα_eq, zero_mul, add_zero] at h
        exact h
      have hgap_eta : v - u < (A *ᵥ x) ⬝ᵥ η - b ⬝ᵥ η := by linarith only [hb_lt, hAx_gt]
      have hdual_eq : dualBound A b c y = c ⬝ᵥ x + M * ((A *ᵥ x) ⬝ᵥ η - b ⬝ᵥ η) := by
        unfold dualBound
        rw [← hx_min]
        unfold EqualityOrbit.reweight
        rw [add_dotProduct, EqualityOrbit.dotProduct_transpose_mulVec]
        simp only [y, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm b η,
          dotProduct_comm η (A *ᵥ x)]
        ring
      have hcx_ge : cmin ≤ c ⬝ᵥ x := min_sum_le_dot c hx_box
      have hM_ge : (t - cmin + 1) / (v - u) ≤ M := le_max_right _ _
      have hM_mul : t - cmin + 1 ≤ M * (v - u) := by
        have := (div_le_iff₀ hδ_pos).mp hM_ge
        linarith only [this]
      have hM_strict : M * (v - u) < M * ((A *ᵥ x) ⬝ᵥ η - b ⬝ᵥ η) :=
        mul_lt_mul_of_pos_left hgap_eta hM_pos
      linarith only [hdual_eq, hcx_ge, hM_mul, hM_strict]
    · let y : m → ℝ := α⁻¹ • η
      obtain ⟨x, hx_box, hx_min⟩ := exists_box_min_dot (EqualityOrbit.reweight A c y)
      refine ⟨y, ?_⟩
      have hbt_lt : b ⬝ᵥ η + α * t < u := by
        have h := hR_lt (b, t) ⟨rfl, le_rfl⟩
        rw [hf_eval] at h
        exact h
      have hSx_gt : v < (A *ᵥ x) ⬝ᵥ η + α * (c ⬝ᵥ x) := by
        have h := hS_gt (Φ x) ⟨x, hx_box, rfl⟩
        change v < f (A *ᵥ x, c ⬝ᵥ x) at h
        rw [hf_eval] at h
        exact h
      have hlt_comb : b ⬝ᵥ η + α * t < (A *ᵥ x) ⬝ᵥ η + α * (c ⬝ᵥ x) :=
        lt_trans hbt_lt (lt_trans huv hSx_gt)
      have hrew_dot :
          α * (EqualityOrbit.reweight A c y ⬝ᵥ x - b ⬝ᵥ y) =
            (A *ᵥ x) ⬝ᵥ η + α * (c ⬝ᵥ x) - b ⬝ᵥ η := by
        unfold EqualityOrbit.reweight
        rw [add_dotProduct, EqualityOrbit.dotProduct_transpose_mulVec]
        simp only [y, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm b η,
          dotProduct_comm η (A *ᵥ x)]
        have hα_ne : α ≠ 0 := hα_pos.ne'
        field_simp [hα_ne]
        ring
      have hdual_eq : dualBound A b c y = EqualityOrbit.reweight A c y ⬝ᵥ x - b ⬝ᵥ y := by
        unfold dualBound
        rw [hx_min]
      rw [hdual_eq]
      nlinarith [hrew_dot, hlt_comb, hα_pos]

/-- A dual witness gives a bound above `t` if and only if the box LP is infeasible or has a minimum above `t`. -/
theorem exists_dualBound_gt_iff_empty_or_min_gt [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (t : ℝ) :
    (∃ y : m → ℝ, t < dualBound A b c y) ↔
      (boxFeasible A b = ∅ ∨
        ∃ x : n → ℝ, EqualityOrbit.IsOpt (boxFeasible A b) c x ∧ t < c ⬝ᵥ x) := by
  rw [exists_dualBound_gt_iff]
  constructor
  · intro hstrict
    rcases (boxFeasible A b).eq_empty_or_nonempty with hemp | hne
    · exact Or.inl hemp
    · obtain ⟨x, hx_opt⟩ := exists_isOpt_boxFeasible A b c hne
      exact Or.inr ⟨x, hx_opt, hstrict x hx_opt.1⟩
  · rintro (hemp | ⟨x, hx_opt, hlt⟩) x' hx'
    · rw [hemp] at hx'
      exact False.elim hx'
    · exact lt_of_lt_of_le hlt (hx_opt.2 x' hx')

end StrictThreshold

section StrongDuality

variable {m n : Type*}

private def finConeIdx {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : ι → E) (t : Finset ι) : Set E :=
  { x | ∃ w : ι → ℝ, (∀ i ∈ t, 0 ≤ w i) ∧ x = ∑ i ∈ t, w i • g i }

private def conicSpan {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (g : ι → E) : Set E :=
  finConeIdx g Finset.univ

private lemma zero_mem_finConeIdx {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : ι → E) (t : Finset ι) : (0 : E) ∈ finConeIdx g t :=
  ⟨0, fun _ _ => le_rfl, by simp⟩

private lemma smul_mem_finConeIdx {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : ι → E) (t : Finset ι) {a : ℝ} (ha : 0 ≤ a) {x : E} (hx : x ∈ finConeIdx g t) :
    a • x ∈ finConeIdx g t := by
  rcases hx with ⟨w, hw, rfl⟩
  refine ⟨fun i => a * w i, fun i hi => mul_nonneg ha (hw i hi), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul]

private lemma mem_conicSpan_single {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid E] [Module ℝ E] (g : ι → E) (i : ι) :
    g i ∈ conicSpan g := by
  refine ⟨Pi.single i (1 : ℝ), fun j _ => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_apply]

private lemma convex_finConeIdx {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : ι → E) (t : Finset ι) : Convex ℝ (finConeIdx g t) := by
  rintro x ⟨w₁, hw₁, rfl⟩ y ⟨w₂, hw₂, rfl⟩ a b ha hb _
  refine ⟨fun i => a * w₁ i + b * w₂ i,
    fun i hi => add_nonneg (mul_nonneg ha (hw₁ i hi)) (mul_nonneg hb (hw₂ i hi)), ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul, mul_smul, mul_smul]

private lemma finConeIdx_mono {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : ι → E) {s t : Finset ι} (hst : s ⊆ t) :
    finConeIdx g s ⊆ finConeIdx g t := by
  classical
  rintro x ⟨w, hw, rfl⟩
  refine ⟨fun i => if i ∈ s then w i else 0, fun i _ => ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hw i hi
    · exact le_rfl
  · rw [← Finset.sum_subset hst]
    · refine Finset.sum_congr rfl fun i hi => by dsimp only; rw [if_pos hi]
    · intro i _ hi
      dsimp only
      rw [if_neg hi, zero_smul]

private lemma mem_finConeIdx_erase {ι E : Type*} [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E]
    {g : ι → E} {t : Finset ι}
    (hdep : ¬ LinearIndependent ℝ (fun i : t => g i))
    {x : E} (hx : x ∈ finConeIdx g t) :
    ∃ i₀ ∈ t, x ∈ finConeIdx g (t.erase i₀) := by
  rcases hx with ⟨w, hw, rfl⟩
  rw [Fintype.linearIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨c₀, hc₀_sum, j₀, hj₀_ne⟩ := hdep
  let d : ι → ℝ := fun i =>
    if hi : i ∈ t then (if 0 < c₀ j₀ then c₀ ⟨i, hi⟩ else -c₀ ⟨i, hi⟩) else 0
  have hd_sum : ∑ i ∈ t, d i • g i = 0 := by
    have hrew :
        (∑ i ∈ t, d i • g i) =
          if 0 < c₀ j₀ then ∑ i : t, c₀ i • g i else -(∑ i : t, c₀ i • g i) := by
      split_ifs with hpos
      · rw [← Finset.sum_attach t]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [d, i.2, hpos]
      · rw [← Finset.sum_attach t, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [d, i.2, hpos]
    rw [hrew, hc₀_sum]
    split_ifs <;> simp
  have hd_pos : ∃ i ∈ t, 0 < d i := by
    refine ⟨j₀.1, j₀.2, ?_⟩
    simp only [d, dif_pos j₀.2]
    split_ifs with hpos
    · exact hpos
    · have hlt : c₀ j₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj₀_ne
      linarith only [hlt]
  let pos : Finset ι := t.filter (fun i => 0 < d i)
  have hpos_ne : pos.Nonempty := by
    obtain ⟨i, hi, hdi⟩ := hd_pos
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hdi⟩⟩
  obtain ⟨i₀, hi₀_pos, hi₀_min⟩ := pos.exists_min_image (fun i => w i / d i) hpos_ne
  have hi₀_t : i₀ ∈ t := (Finset.mem_filter.mp hi₀_pos).1
  have hdi₀ : 0 < d i₀ := (Finset.mem_filter.mp hi₀_pos).2
  let r : ℝ := w i₀ / d i₀
  have hr_nonneg : 0 ≤ r := div_nonneg (hw i₀ hi₀_t) hdi₀.le
  let w' : ι → ℝ := fun i => w i - r * d i
  have hw'_i₀ : w' i₀ = 0 := by
    dsimp [w', r]
    field_simp [hdi₀.ne']
  refine ⟨i₀, hi₀_t, w', ?_, ?_⟩
  · intro i hi
    have hi_t : i ∈ t := Finset.mem_of_mem_erase hi
    dsimp [w']
    by_cases hdi : 0 < d i
    · have hi_pos : i ∈ pos := Finset.mem_filter.mpr ⟨hi_t, hdi⟩
      have hle : r ≤ w i / d i := hi₀_min i hi_pos
      have hmul : r * d i ≤ w i := (le_div_iff₀ hdi).mp hle
      linarith only [hmul]
    · have hdi_le : d i ≤ 0 := not_lt.mp hdi
      have hmul : r * d i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr_nonneg hdi_le
      linarith only [hw i hi_t, hmul]
  · have herase : ∑ i ∈ t.erase i₀, w' i • g i = ∑ i ∈ t, w' i • g i := by
      rw [← Finset.add_sum_erase t (fun i => w' i • g i) hi₀_t, hw'_i₀, zero_smul, zero_add]
    rw [herase]
    calc
      ∑ i ∈ t, w i • g i
          = (∑ i ∈ t, w i • g i) - r • (∑ i ∈ t, d i • g i) := by
              rw [hd_sum, smul_zero, sub_zero]
      _ = ∑ i ∈ t, (w i • g i - r • (d i • g i)) := by
              rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ i ∈ t, w' i • g i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp [w']
              rw [sub_smul, mul_smul]

private lemma exists_linearIndependent_sub_finConeIdx {ι E : Type*} [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E]
    (g : ι → E) (t : Finset ι) {x : E} (hx : x ∈ finConeIdx g t) :
    ∃ u ⊆ t, LinearIndependent ℝ (fun i : u => g i) ∧ x ∈ finConeIdx g u := by
  induction hk : t.card using Nat.strong_induction_on generalizing t with
  | h k ih =>
    by_cases hind : LinearIndependent ℝ (fun i : t => g i)
    · exact ⟨t, Finset.Subset.rfl, hind, hx⟩
    · obtain ⟨i₀, hi₀, hx'⟩ := mem_finConeIdx_erase hind hx
      have hlt : (t.erase i₀).card < k := by
        rw [← hk]
        exact Finset.card_erase_lt_of_mem hi₀
      obtain ⟨u, hu_sub, hu_ind, hx_u⟩ := ih _ hlt (t.erase i₀) hx' rfl
      exact ⟨u, hu_sub.trans (Finset.erase_subset i₀ t), hu_ind, hx_u⟩

private lemma isClosed_finConeIdx_of_linearIndependent {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (g : ι → E) (u : Finset ι) (hu : LinearIndependent ℝ (fun i : u => g i)) :
    IsClosed (finConeIdx g u) := by
  let φ : (u → ℝ) →ₗ[ℝ] E :=
    { toFun := fun w => ∑ i : u, w i • g i
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a w => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hsum : ∑ i : u, w i • g i = 0 := hw
    ext i
    exact Fintype.linearIndependent_iff.mp hu w hsum i
  let e : (u → ℝ) ≃L[ℝ] LinearMap.range φ :=
    (LinearEquiv.ofInjective φ hφ_inj).toContinuousLinearEquiv
  let Q : Set (u → ℝ) := { w | ∀ i : u, 0 ≤ w i }
  have hQ_closed : IsClosed Q := by
    have hset : Q = ⋂ i : u, { w : u → ℝ | (0 : ℝ) ≤ w i } := by
      ext w
      simp [Q]
    rw [hset]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hrange_closed : IsClosed (LinearMap.range φ : Set E) :=
    (LinearMap.range φ).closed_of_finiteDimensional
  have himg_closed : IsClosed ((Subtype.val : LinearMap.range φ → E) '' (e '' Q)) := by
    have h1 : IsClosed (e '' Q) := e.toHomeomorph.isClosed_image.mpr hQ_closed
    exact hrange_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp h1
  have hEq : finConeIdx g u = (Subtype.val : LinearMap.range φ → E) '' (e '' Q) := by
    classical
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e (fun i : u => w i.1), ⟨fun i : u => w i.1, fun i => hw i.1 i.2, rfl⟩, ?_⟩
      change ∑ i : u, w i.1 • g i.1 = ∑ i ∈ u, w i • g i
      exact Finset.sum_attach u (fun i => w i • g i)
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨fun i => if hi : i ∈ u then w ⟨i, hi⟩ else 0,
        fun i hi => by simp only [dif_pos hi]; exact hw ⟨i, hi⟩, ?_⟩
      change ∑ i : u, w i • g i = ∑ i ∈ u, (if hi : i ∈ u then w ⟨i, hi⟩ else 0) • g i
      rw [← Finset.sum_attach u]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
  rw [hEq]
  exact himg_closed

private lemma isClosed_conicSpan {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (g : ι → E) : IsClosed (conicSpan g) := by
  classical
  let indSubs : Finset (Finset ι) :=
    (Finset.univ : Finset ι).powerset.filter (fun u => LinearIndependent ℝ (fun i : u => g i))
  have hEq : conicSpan g = ⋃ u ∈ indSubs, finConeIdx g u := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨u, _, hu_ind, hx_u⟩ := exists_linearIndependent_sub_finConeIdx g Finset.univ hx
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ u), hu_ind⟩, hx_u⟩
    · rintro ⟨u, _, hx_u⟩
      exact finConeIdx_mono g (Finset.subset_univ u) hx_u
  rw [hEq]
  refine indSubs.finite_toSet.isClosed_biUnion fun u hu => ?_
  exact isClosed_finConeIdx_of_linearIndependent g u (Finset.mem_filter.mp hu).2

/-- Strong duality: each feasible box linear program has a primal minimizer and a dual maximizer with equal value. -/
theorem exists_dualBound_eq_min [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hne : (boxFeasible A b).Nonempty) :
    ∃ (x : n → ℝ) (y : m → ℝ),
      EqualityOrbit.IsOpt (boxFeasible A b) c x ∧
      dualBound A b c y = c ⬝ᵥ x ∧
      ∀ y' : m → ℝ, dualBound A b c y' ≤ dualBound A b c y := by
  classical
  obtain ⟨x, hx_opt⟩ := exists_isOpt_boxFeasible A b c hne
  let g : (m ⊕ m) ⊕ (n ⊕ n) → (n → ℝ)
    | Sum.inl (Sum.inl k) => Aᵀ *ᵥ Pi.single k (1 : ℝ)
    | Sum.inl (Sum.inr k) => -(Aᵀ *ᵥ Pi.single k (1 : ℝ))
    | Sum.inr (Sum.inl j) => if x j = 0 then -Pi.single j (1 : ℝ) else 0
    | Sum.inr (Sum.inr j) => if x j = 1 then Pi.single j (1 : ℝ) else 0
  have hmem : -c ∈ conicSpan g := by
    by_contra hnot
    have hconv : Convex ℝ (conicSpan g) := convex_finConeIdx g Finset.univ
    have hclosed : IsClosed (conicSpan g) := isClosed_conicSpan g
    obtain ⟨f, α, hfc_lt, hcone_gt⟩ :=
      geometric_hahn_banach_point_closed hconv hclosed hnot
    have hα_lt_zero : α < 0 := by
      have h0 := hcone_gt 0 (zero_mem_finConeIdx g Finset.univ)
      rw [map_zero] at h0
      exact h0
    have hfc_neg : f (-c) < 0 := lt_trans hfc_lt hα_lt_zero
    have hfg_nonneg : ∀ i, 0 ≤ f (g i) := by
      intro i
      by_contra hneg
      have hlt : f (g i) < 0 := not_le.mp hneg
      let s : ℝ := (|α| + 1) / (-f (g i))
      have hs_pos : 0 < s := div_pos (by positivity) (by linarith only [hlt])
      have hmem_s : s • g i ∈ conicSpan g :=
        smul_mem_finConeIdx g Finset.univ hs_pos.le (mem_conicSpan_single g i)
      have hgt := hcone_gt (s • g i) hmem_s
      rw [map_smul, smul_eq_mul] at hgt
      have hval : s * f (g i) = -(|α| + 1) := by
        dsimp [s]
        field_simp [hlt.ne]
        ring
      have habs : -|α| ≤ α := neg_abs_le α
      linarith only [hgt, hval, habs]
    let d : n → ℝ := fun j => f (Pi.single j (1 : ℝ))
    have hf_dot : ∀ z : n → ℝ, f z = d ⬝ᵥ z := by
      intro z
      have hz : z = ∑ j : n, z j • (Pi.single j (1 : ℝ) : n → ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]
      unfold dotProduct
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let δ : n → ℝ := -d
    have hcd_neg : c ⬝ᵥ δ < 0 := by
      have h1 : f (-c) = d ⬝ᵥ (-c) := hf_dot (-c)
      have h2 : d ⬝ᵥ (-c) = c ⬝ᵥ δ := by
        simp [δ, dotProduct_neg, neg_dotProduct, dotProduct_comm]
      linarith only [hfc_neg, h1, h2]
    have hAδ : A *ᵥ δ = 0 := by
      ext k
      have hpos := hfg_nonneg (Sum.inl (Sum.inl k))
      have hneg := hfg_nonneg (Sum.inl (Sum.inr k))
      dsimp [g] at hpos hneg
      rw [hf_dot] at hpos
      rw [map_neg, hf_dot] at hneg
      have hdot_k : d ⬝ᵥ (Aᵀ *ᵥ Pi.single k (1 : ℝ)) = (A *ᵥ d) k := by
        rw [dotProduct_comm, EqualityOrbit.dotProduct_transpose_mulVec]
        simp [dotProduct, Pi.single_apply]
      have hAd_k : (A *ᵥ d) k = 0 := by linarith only [hpos, hneg, hdot_k]
      simp [δ, Matrix.mulVec_neg, hAd_k]
    have hδ_zero : ∀ j, x j = 0 → 0 ≤ δ j := by
      intro j hxj
      have h := hfg_nonneg (Sum.inr (Sum.inl j))
      dsimp [g] at h
      rw [if_pos hxj, map_neg] at h
      have : δ j = -f (Pi.single j (1 : ℝ)) := rfl
      linarith only [h, this]
    have hδ_one : ∀ j, x j = 1 → δ j ≤ 0 := by
      intro j hxj
      have h := hfg_nonneg (Sum.inr (Sum.inr j))
      dsimp [g] at h
      rw [if_pos hxj] at h
      have : δ j = -f (Pi.single j (1 : ℝ)) := rfl
      linarith only [h, this]
    let step : n → ℝ := fun j =>
      if 0 < δ j then (1 - x j) / δ j
      else if δ j < 0 then x j / (-δ j)
      else 1
    have hstep_pos : ∀ j, 0 < step j := by
      intro j
      dsimp [step]
      split_ifs with hpos hneg
      · have hne1 : x j ≠ 1 := fun h1 => by linarith only [hδ_one j h1, hpos]
        have hlt1 : x j < 1 := lt_of_le_of_ne (hx_opt.1.2 j).2 hne1
        exact div_pos (sub_pos.mpr hlt1) hpos
      · have hne0 : x j ≠ 0 := fun h0 => by linarith only [hδ_zero j h0, hneg]
        have hgt0 : 0 < x j := lt_of_le_of_ne (hx_opt.1.2 j).1 hne0.symm
        exact div_pos hgt0 (by linarith only [hneg])
      · exact zero_lt_one
    let steps : Finset ℝ := insert (1 : ℝ) (Finset.univ.image step)
    let ε : ℝ := steps.min' (Finset.insert_nonempty _ _)
    have hε_pos : 0 < ε := by
      refine (Finset.lt_min'_iff steps (Finset.insert_nonempty _ _)).mpr ?_
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | himg
      · exact zero_lt_one
      · rcases Finset.mem_image.mp himg with ⟨j, _, rfl⟩
        exact hstep_pos j
    have hε_le : ∀ j, ε ≤ step j := fun j =>
      Finset.min'_le steps (step j)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem step (Finset.mem_univ j)))
    let x' : n → ℝ := x + ε • δ
    have hx'_feas : x' ∈ boxFeasible A b := by
      refine ⟨?_, ?_⟩
      · simp only [x', Matrix.mulVec_add, Matrix.mulVec_smul, hAδ, smul_zero, add_zero, hx_opt.1.1]
      · intro j
        have hbox := hx_opt.1.2 j
        have hle := hε_le j
        dsimp [x', step] at hle ⊢
        rcases lt_trichotomy (δ j) 0 with hneg | hzero | hpos
        · rw [if_neg (not_lt.mpr hneg.le), if_pos hneg] at hle
          have hmul : ε * (-δ j) ≤ x j := (le_div_iff₀ (by linarith only [hneg])).mp hle
          constructor <;> nlinarith [hbox.1, hbox.2, hε_pos, hneg, hmul]
        · rw [hzero, mul_zero, add_zero]
          exact hbox
        · rw [if_pos hpos] at hle
          have hmul : ε * δ j ≤ 1 - x j := (le_div_iff₀ hpos).mp hle
          constructor <;> nlinarith [hbox.1, hbox.2, hε_pos, hpos, hmul]
    have hx'_lt : c ⬝ᵥ x' < c ⬝ᵥ x := by
      have hdot : c ⬝ᵥ x' = c ⬝ᵥ x + ε * (c ⬝ᵥ δ) := by
        simp [x', dotProduct_add, dotProduct_smul, smul_eq_mul]
      nlinarith [hdot, hε_pos, hcd_neg]
    linarith only [hx'_lt, hx_opt.2 x' hx'_feas]
  rcases hmem with ⟨w, hw, hsum⟩
  let y : m → ℝ := fun k => w (Sum.inl (Sum.inl k)) - w (Sum.inl (Sum.inr k))
  let u : n → ℝ := fun j => if x j = 0 then w (Sum.inr (Sum.inl j)) else 0
  let v : n → ℝ := fun j => if x j = 1 then w (Sum.inr (Sum.inr j)) else 0
  have hdecomp : -c = Aᵀ *ᵥ y - u + v := by
    have hsplit :
        (∑ i : (m ⊕ m) ⊕ (n ⊕ n), w i • g i) =
          ((∑ k : m, w (Sum.inl (Sum.inl k)) • g (Sum.inl (Sum.inl k))) +
            (∑ k : m, w (Sum.inl (Sum.inr k)) • g (Sum.inl (Sum.inr k)))) +
          ((∑ j : n, w (Sum.inr (Sum.inl j)) • g (Sum.inr (Sum.inl j))) +
            (∑ j : n, w (Sum.inr (Sum.inr j)) • g (Sum.inr (Sum.inr j)))) := by
      simp only [Fintype.sum_sum_type]
    rw [hsum, hsplit]
    have hA_part :
        (∑ k : m, w (Sum.inl (Sum.inl k)) • g (Sum.inl (Sum.inl k))) +
          (∑ k : m, w (Sum.inl (Sum.inr k)) • g (Sum.inl (Sum.inr k))) = Aᵀ *ᵥ y := by
      rw [← Finset.sum_add_distrib]
      ext j
      simp only [g, smul_neg, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, y]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hu_part :
        (∑ j : n, w (Sum.inr (Sum.inl j)) • g (Sum.inr (Sum.inl j))) = -u := by
      ext j
      simp only [g, u, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · split_ifs <;> simp
      · intro j' _ hj'
        split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hj')]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hv_part :
        (∑ j : n, w (Sum.inr (Sum.inr j)) • g (Sum.inr (Sum.inr j))) = v := by
      ext j
      simp only [g, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · split_ifs <;> simp
      · intro j' _ hj'
        split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hj')]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hA_part, hu_part, hv_part]
    abel
  have hrew_eq : EqualityOrbit.reweight A c y = u - v := by
    unfold EqualityOrbit.reweight
    ext j
    have hj := congr_fun hdecomp j
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply] at hj ⊢
    linarith only [hj]
  have hslack_zero : EqualityOrbit.boxSlack (EqualityOrbit.reweight A c y) x = 0 := by
    rw [hrew_eq]
    unfold EqualityOrbit.boxSlack
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h0 : x j = 0
    · have h1 : x j ≠ 1 := by linarith only [h0]
      have hu_nn : 0 ≤ u j := by
        dsimp [u]
        rw [if_pos h0]
        exact hw _ (Finset.mem_univ _)
      have hv_zero : v j = 0 := by dsimp [v]; rw [if_neg h1]
      simp only [Pi.sub_apply, hv_zero, sub_zero, h0, mul_zero, zero_add]
      rw [max_eq_right (by linarith only [hu_nn] : -u j ≤ 0), zero_mul]
    · by_cases h1 : x j = 1
      · have hu_zero : u j = 0 := by dsimp [u]; rw [if_neg h0]
        have hv_nn : 0 ≤ v j := by
          dsimp [v]
          rw [if_pos h1]
          exact hw _ (Finset.mem_univ _)
        simp only [Pi.sub_apply, hu_zero, zero_sub, h1, sub_self, mul_zero, add_zero]
        rw [max_eq_right (by linarith only [hv_nn] : -v j ≤ 0), zero_mul]
      · have hu_zero : u j = 0 := by dsimp [u]; rw [if_neg h0]
        have hv_zero : v j = 0 := by dsimp [v]; rw [if_neg h1]
        simp [hu_zero, hv_zero]
  have hdual_eq : dualBound A b c y = c ⬝ᵥ x := by
    have hgap := sub_dualBound_eq_boxSlack A b c y hx_opt.1.1
    linarith only [hgap, hslack_zero]
  refine ⟨x, y, hx_opt, hdual_eq, fun y' => ?_⟩
  rw [hdual_eq]
  exact dualBound_le A b c y' hx_opt.1

/-- A feasible incumbent of a box LP is optimal if and only if an orbit shift gives zero `boxSlack`. -/
theorem isOpt_boxFeasible_iff_exists_zero_boxSlack [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ boxFeasible A b) :
    EqualityOrbit.IsOpt (boxFeasible A b) c x₀ ↔
      ∃ y : m → ℝ, EqualityOrbit.boxSlack (EqualityOrbit.reweight A c y) x₀ = 0 := by
  constructor
  · intro hopt
    obtain ⟨x, y, hx_opt, hdual_eq, _⟩ := exists_dualBound_eq_min A b c ⟨x₀, hx₀⟩
    have hval : c ⬝ᵥ x₀ = c ⬝ᵥ x := le_antisymm (hopt.2 x hx_opt.1) (hx_opt.2 x₀ hx₀)
    have hgap := sub_dualBound_eq_boxSlack A b c y hx₀.1
    exact ⟨y, by linarith only [hgap, hdual_eq, hval]⟩
  · rintro ⟨y, hzero⟩
    exact EqualityOrbit.isOpt_of_zero_boxSlack A b (boxFeasible A b)
      (fun z hz => hz.1) (fun z hz => hz.2) c y hx₀ hzero

end StrongDuality

section CoordinateFixing

variable {m n : Type*}

/-- The box LP feasible set with coordinate `i` fixed to `v`. -/
def boxFeasibleFix [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (i : n) (v : ℝ) :
    Set (n → ℝ) :=
  { x | x ∈ boxFeasible A b ∧ x i = v }

/-- Matrix `A` with one added equality row for coordinate `i`. -/
def extendMatrix [DecidableEq n] (A : Matrix m n ℝ) (i : n) : Matrix (Option m) n ℝ
  | none, j => if j = i then 1 else 0
  | some k, j => A k j

/-- Right-hand side `b` with value `v` on the added row. -/
def extendRhs (b : m → ℝ) (v : ℝ) : Option m → ℝ
  | none => v
  | some k => b k

/-- The extended equality system with `x i = v` defines the same feasible set as the branch. -/
theorem boxFeasible_extend [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (i : n) (v : ℝ) :
    boxFeasible (extendMatrix A i) (extendRhs b v) = boxFeasibleFix A b i v := by
  ext x
  simp only [boxFeasible, boxFeasibleFix, Set.mem_setOf_eq]
  constructor
  · rintro ⟨heq, hbox⟩
    refine ⟨⟨?_, hbox⟩, ?_⟩
    · ext k
      simpa [extendMatrix, extendRhs, Matrix.mulVec, dotProduct] using congr_fun heq (some k)
    · have h0 := congr_fun heq none
      simpa [extendMatrix, extendRhs, Matrix.mulVec, dotProduct] using h0
  · rintro ⟨⟨hAx, hbox⟩, hxi⟩
    refine ⟨?_, hbox⟩
    ext o
    cases o with
    | none =>
      simpa [extendMatrix, extendRhs, Matrix.mulVec, dotProduct] using hxi
    | some k =>
      simpa [extendMatrix, extendRhs, Matrix.mulVec, dotProduct] using congr_fun hAx k

/-- Dual bound on the `x i = 0` branch with `0` in place of the `i`-th min term. -/
def dualBoundFixZero [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y : m → ℝ) : ℝ :=
  (∑ j, if j = i then 0 else min 0 (EqualityOrbit.reweight A c y j)) - b ⬝ᵥ y

/-- Dual bound on the `x i = 1` branch with `r i` in place of the `i`-th min term. -/
def dualBoundFixOne [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y : m → ℝ) : ℝ :=
  (∑ j,
    if j = i then EqualityOrbit.reweight A c y i
    else min 0 (EqualityOrbit.reweight A c y j)) - b ⬝ᵥ y

/-- The bound `dualBoundFixZero` equals `dualBound` plus `max (-r i) 0`. -/
theorem dualBoundFixZero_eq_add_max [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y : m → ℝ) :
    dualBoundFixZero A b c i y =
      dualBound A b c y + max (-EqualityOrbit.reweight A c y i) 0 := by
  unfold dualBoundFixZero dualBound
  have hdiff :
      (∑ j, if j = i then 0 else min 0 (EqualityOrbit.reweight A c y j)) -
        (∑ j, min 0 (EqualityOrbit.reweight A c y j)) =
          max (-EqualityOrbit.reweight A c y i) 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [if_pos rfl, min_zero_eq_neg_max_neg]
      ring
    · intro j _ hj
      rw [if_neg hj, sub_self]
    · intro h; exact (h (Finset.mem_univ i)).elim
  linarith only [hdiff]

/-- The bound `dualBoundFixOne` equals `dualBound` plus `max (r i) 0`. -/
theorem dualBoundFixOne_eq_add_max [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y : m → ℝ) :
    dualBoundFixOne A b c i y =
      dualBound A b c y + max (EqualityOrbit.reweight A c y i) 0 := by
  unfold dualBoundFixOne dualBound
  have hdiff :
      (∑ j,
        if j = i then EqualityOrbit.reweight A c y i
        else min 0 (EqualityOrbit.reweight A c y j)) -
        (∑ j, min 0 (EqualityOrbit.reweight A c y j)) =
          max (EqualityOrbit.reweight A c y i) 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [if_pos rfl]
      rcases le_total (EqualityOrbit.reweight A c y i) 0 with h | h
      · rw [min_eq_right h, max_eq_right h, sub_self]
      · rw [min_eq_left h, max_eq_left h, sub_zero]
    · intro j _ hj
      rw [if_neg hj, sub_self]
    · intro h; exact (h (Finset.mem_univ i)).elim
  linarith only [hdiff]

private lemma reweight_extend [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (c : n → ℝ) (i : n) (y' : Option m → ℝ) (j : n) :
    EqualityOrbit.reweight (extendMatrix A i) c y' j =
      EqualityOrbit.reweight A c (fun k => y' (some k)) j + (if j = i then y' none else 0) := by
  unfold EqualityOrbit.reweight
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fintype.sum_option, extendMatrix]
  split_ifs with h
  · ring
  · ring

private lemma dotProduct_extendRhs [Fintype m]
    (b : m → ℝ) (v : ℝ) (y' : Option m → ℝ) :
    extendRhs b v ⬝ᵥ y' = v * y' none + b ⬝ᵥ (fun k => y' (some k)) := by
  unfold dotProduct
  rw [Fintype.sum_option]
  rfl

/-- Each dual value on the `x i = 0` extended system is less than or equal to `dualBoundFixZero`. -/
theorem dualBound_extend_zero_le_fixZero [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y' : Option m → ℝ) :
    dualBound (extendMatrix A i) (extendRhs b 0) c y' ≤
      dualBoundFixZero A b c i (fun k => y' (some k)) := by
  unfold dualBound dualBoundFixZero
  rw [dotProduct_extendRhs, zero_mul, zero_add]
  have hsum :
      (∑ j, min 0 (EqualityOrbit.reweight (extendMatrix A i) c y' j)) ≤
        ∑ j, if j = i then 0 else min 0 (EqualityOrbit.reweight A c (fun k => y' (some k)) j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [reweight_extend]
    split_ifs with h
    · exact min_le_left _ _
    · rw [add_zero]
  linarith only [hsum]

/-- The choice `-r i` for the added multiplier on the `x i = 0` extended system gives `dualBoundFixZero`. -/
theorem dualBound_extend_zero_opt_eq_fixZero [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y : m → ℝ) :
    dualBound (extendMatrix A i) (extendRhs b 0) c
        (Option.elim' (-EqualityOrbit.reweight A c y i) y) =
      dualBoundFixZero A b c i y := by
  unfold dualBound dualBoundFixZero
  rw [dotProduct_extendRhs, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [reweight_extend]
  split_ifs with h
  · subst h
    simp
  · simp

/-- Each dual value on the `x i = 1` extended system is less than or equal to `dualBoundFixOne`. -/
theorem dualBound_extend_one_le_fixOne [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y' : Option m → ℝ) :
    dualBound (extendMatrix A i) (extendRhs b 1) c y' ≤
      dualBoundFixOne A b c i (fun k => y' (some k)) := by
  unfold dualBound dualBoundFixOne
  rw [dotProduct_extendRhs, one_mul]
  let y : m → ℝ := fun k => y' (some k)
  have hdiff :
      (∑ j, min 0 (EqualityOrbit.reweight (extendMatrix A i) c y' j)) -
        (∑ j, if j = i then EqualityOrbit.reweight A c y i else min 0 (EqualityOrbit.reweight A c y j)) ≤
          y' none := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [if_pos rfl, reweight_extend, if_pos rfl]
      have hle : min 0 (EqualityOrbit.reweight A c y i + y' none) ≤
          EqualityOrbit.reweight A c y i + y' none := min_le_right _ _
      linarith only [hle]
    · intro j _ hj
      rw [if_neg hj, reweight_extend, if_neg hj, add_zero, sub_self]
    · intro h; exact (h (Finset.mem_univ i)).elim
  linarith only [hdiff]

/-- The choice `-r i` for the added multiplier on the `x i = 1` extended system gives `dualBoundFixOne`. -/
theorem dualBound_extend_one_opt_eq_fixOne [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y : m → ℝ) :
    dualBound (extendMatrix A i) (extendRhs b 1) c
        (Option.elim' (-EqualityOrbit.reweight A c y i) y) =
      dualBoundFixOne A b c i y := by
  unfold dualBound dualBoundFixOne
  rw [dotProduct_extendRhs, one_mul]
  have hsum :
      (∑ j, min 0 (EqualityOrbit.reweight (extendMatrix A i) c
          (Option.elim' (-EqualityOrbit.reweight A c y i) y) j)) -
        (∑ j, if j = i then EqualityOrbit.reweight A c y i
          else min 0 (EqualityOrbit.reweight A c y j)) =
          -EqualityOrbit.reweight A c y i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [if_pos rfl, reweight_extend, if_pos rfl]
      simp
    · intro j _ hj
      rw [if_neg hj, reweight_extend, if_neg hj]
      simp
    · intro h; exact (h (Finset.mem_univ i)).elim
  change _ - (-EqualityOrbit.reweight A c y i + b ⬝ᵥ y) = _
  linarith only [hsum]

/-- Weak duality on the `x i = 0` branch. -/
theorem dualBoundFixZero_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y : m → ℝ)
    {x : n → ℝ} (hx : x ∈ boxFeasibleFix A b i 0) :
    dualBoundFixZero A b c i y ≤ c ⬝ᵥ x := by
  rw [← dualBound_extend_zero_opt_eq_fixZero]
  rw [← boxFeasible_extend] at hx
  exact dualBound_le (extendMatrix A i) (extendRhs b 0) c _ hx

/-- Weak duality on the `x i = 1` branch. -/
theorem dualBoundFixOne_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y : m → ℝ)
    {x : n → ℝ} (hx : x ∈ boxFeasibleFix A b i 1) :
    dualBoundFixOne A b c i y ≤ c ⬝ᵥ x := by
  rw [← dualBound_extend_one_opt_eq_fixOne]
  rw [← boxFeasible_extend] at hx
  exact dualBound_le (extendMatrix A i) (extendRhs b 1) c _ hx

/-- Strong duality on the `x i = 0` branch. -/
theorem exists_dualBoundFixZero_eq_min [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n)
    (hne : (boxFeasibleFix A b i 0).Nonempty) :
    ∃ (x : n → ℝ) (y : m → ℝ),
      EqualityOrbit.IsOpt (boxFeasibleFix A b i 0) c x ∧
      dualBoundFixZero A b c i y = c ⬝ᵥ x ∧
      ∀ y' : m → ℝ, dualBoundFixZero A b c i y' ≤ dualBoundFixZero A b c i y := by
  have hne' : (boxFeasible (extendMatrix A i) (extendRhs b 0)).Nonempty := by
    rwa [boxFeasible_extend]
  obtain ⟨x, y', hx_opt, hdual_eq, _⟩ :=
    exists_dualBound_eq_min (extendMatrix A i) (extendRhs b 0) c hne'
  rw [boxFeasible_extend] at hx_opt
  let y : m → ℝ := fun k => y' (some k)
  have hle1 : dualBound (extendMatrix A i) (extendRhs b 0) c y' ≤ dualBoundFixZero A b c i y :=
    dualBound_extend_zero_le_fixZero A b c i y'
  have hle2 : dualBoundFixZero A b c i y ≤ c ⬝ᵥ x :=
    dualBoundFixZero_le A b c i y hx_opt.1
  have heq : dualBoundFixZero A b c i y = c ⬝ᵥ x := by linarith only [hdual_eq, hle1, hle2]
  exact ⟨x, y, hx_opt, heq, fun y'' => heq.symm ▸ dualBoundFixZero_le A b c i y'' hx_opt.1⟩

/-- Strong duality on the `x i = 1` branch. -/
theorem exists_dualBoundFixOne_eq_min [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n)
    (hne : (boxFeasibleFix A b i 1).Nonempty) :
    ∃ (x : n → ℝ) (y : m → ℝ),
      EqualityOrbit.IsOpt (boxFeasibleFix A b i 1) c x ∧
      dualBoundFixOne A b c i y = c ⬝ᵥ x ∧
      ∀ y' : m → ℝ, dualBoundFixOne A b c i y' ≤ dualBoundFixOne A b c i y := by
  have hne' : (boxFeasible (extendMatrix A i) (extendRhs b 1)).Nonempty := by
    rwa [boxFeasible_extend]
  obtain ⟨x, y', hx_opt, hdual_eq, _⟩ :=
    exists_dualBound_eq_min (extendMatrix A i) (extendRhs b 1) c hne'
  rw [boxFeasible_extend] at hx_opt
  let y : m → ℝ := fun k => y' (some k)
  have hle1 : dualBound (extendMatrix A i) (extendRhs b 1) c y' ≤ dualBoundFixOne A b c i y :=
    dualBound_extend_one_le_fixOne A b c i y'
  have hle2 : dualBoundFixOne A b c i y ≤ c ⬝ᵥ x :=
    dualBoundFixOne_le A b c i y hx_opt.1
  have heq : dualBoundFixOne A b c i y = c ⬝ᵥ x := by linarith only [hdual_eq, hle1, hle2]
  exact ⟨x, y, hx_opt, heq, fun y'' => heq.symm ▸ dualBoundFixOne_le A b c i y'' hx_opt.1⟩

/-- On a feasible incumbent `x₀`, the box-slack rule for `x i = 1` holds if and only if `dualBoundFixZero` is more than `c ⬝ᵥ x₀`. -/
theorem boxSlack_lt_neg_reweight_iff_gt_dualBoundFixZero [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y : m → ℝ)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ boxFeasible A b) :
    EqualityOrbit.boxSlack (EqualityOrbit.reweight A c y) x₀ <
        -EqualityOrbit.reweight A c y i ↔
      c ⬝ᵥ x₀ < dualBoundFixZero A b c i y := by
  have hgap := sub_dualBound_eq_boxSlack A b c y hx₀.1
  have hnn := boxSlack_nonneg (EqualityOrbit.reweight A c y) x₀ hx₀.2
  rw [dualBoundFixZero_eq_add_max]
  constructor
  · intro hlt
    have hm := le_max_left (-EqualityOrbit.reweight A c y i) 0
    linarith only [hgap, hlt, hm]
  · intro hlt
    rcases le_total (-EqualityOrbit.reweight A c y i) 0 with h | h
    · rw [max_eq_right h] at hlt
      linarith only [hgap, hnn, hlt]
    · rw [max_eq_left h] at hlt
      linarith only [hgap, hlt]

/-- On a feasible incumbent `x₀`, the box-slack rule for `x i = 0` holds if and only if `dualBoundFixOne` is more than `c ⬝ᵥ x₀`. -/
theorem boxSlack_lt_reweight_iff_gt_dualBoundFixOne [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (y : m → ℝ)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ boxFeasible A b) :
    EqualityOrbit.boxSlack (EqualityOrbit.reweight A c y) x₀ <
        EqualityOrbit.reweight A c y i ↔
      c ⬝ᵥ x₀ < dualBoundFixOne A b c i y := by
  have hgap := sub_dualBound_eq_boxSlack A b c y hx₀.1
  have hnn := boxSlack_nonneg (EqualityOrbit.reweight A c y) x₀ hx₀.2
  rw [dualBoundFixOne_eq_add_max]
  constructor
  · intro hlt
    have hm := le_max_left (EqualityOrbit.reweight A c y i) 0
    linarith only [hgap, hlt, hm]
  · intro hlt
    rcases le_total (EqualityOrbit.reweight A c y i) 0 with h | h
    · rw [max_eq_right h] at hlt
      linarith only [hgap, hnn, hlt]
    · rw [max_eq_left h] at hlt
      linarith only [hgap, hlt]

/-- A `dualBoundFixZero` witness gives a value above `t` if and only if an extended-system witness gives a value above `t`. -/
theorem exists_dualBoundFixZero_gt_iff_extend [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (t : ℝ) :
    (∃ y : m → ℝ, t < dualBoundFixZero A b c i y) ↔
      ∃ y' : Option m → ℝ, t < dualBound (extendMatrix A i) (extendRhs b 0) c y' := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Option.elim' (-EqualityOrbit.reweight A c y i) y, ?_⟩
    rwa [dualBound_extend_zero_opt_eq_fixZero]
  · rintro ⟨y', hy'⟩
    exact ⟨fun k => y' (some k), lt_of_lt_of_le hy' (dualBound_extend_zero_le_fixZero A b c i y')⟩

/-- A `dualBoundFixOne` witness gives a value above `t` if and only if an extended-system witness gives a value above `t`. -/
theorem exists_dualBoundFixOne_gt_iff_extend [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (t : ℝ) :
    (∃ y : m → ℝ, t < dualBoundFixOne A b c i y) ↔
      ∃ y' : Option m → ℝ, t < dualBound (extendMatrix A i) (extendRhs b 1) c y' := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Option.elim' (-EqualityOrbit.reweight A c y i) y, ?_⟩
    rwa [dualBound_extend_one_opt_eq_fixOne]
  · rintro ⟨y', hy'⟩
    exact ⟨fun k => y' (some k), lt_of_lt_of_le hy' (dualBound_extend_one_le_fixOne A b c i y')⟩

/-- Strict-threshold characterization of the `x i = 0` branch bound. -/
theorem exists_dualBoundFixZero_gt_iff [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (t : ℝ) :
    (∃ y : m → ℝ, t < dualBoundFixZero A b c i y) ↔
      (boxFeasibleFix A b i 0 = ∅ ∨
        ∃ x : n → ℝ, EqualityOrbit.IsOpt (boxFeasibleFix A b i 0) c x ∧ t < c ⬝ᵥ x) := by
  rw [exists_dualBoundFixZero_gt_iff_extend,
    exists_dualBound_gt_iff_empty_or_min_gt, boxFeasible_extend]

/-- Strict-threshold characterization of the `x i = 1` branch bound. -/
theorem exists_dualBoundFixOne_gt_iff [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n) (t : ℝ) :
    (∃ y : m → ℝ, t < dualBoundFixOne A b c i y) ↔
      (boxFeasibleFix A b i 1 = ∅ ∨
        ∃ x : n → ℝ, EqualityOrbit.IsOpt (boxFeasibleFix A b i 1) c x ∧ t < c ⬝ᵥ x) := by
  rw [exists_dualBoundFixOne_gt_iff_extend,
    exists_dualBound_gt_iff_empty_or_min_gt, boxFeasible_extend]

/-- A box-slack witness for `x i = 1` against `x₀` exists if and only if the `x i = 0` branch is infeasible or has a minimum above `c ⬝ᵥ x₀`. -/
theorem exists_fixOne_boxSlack_witness_iff [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ boxFeasible A b) :
    (∃ y : m → ℝ,
        EqualityOrbit.boxSlack (EqualityOrbit.reweight A c y) x₀ <
          -EqualityOrbit.reweight A c y i) ↔
      (boxFeasibleFix A b i 0 = ∅ ∨
        ∃ x : n → ℝ, EqualityOrbit.IsOpt (boxFeasibleFix A b i 0) c x ∧ c ⬝ᵥ x₀ < c ⬝ᵥ x) := by
  have heq :
      (∃ y : m → ℝ,
          EqualityOrbit.boxSlack (EqualityOrbit.reweight A c y) x₀ <
            -EqualityOrbit.reweight A c y i) ↔
        ∃ y : m → ℝ, c ⬝ᵥ x₀ < dualBoundFixZero A b c i y :=
    exists_congr fun y => boxSlack_lt_neg_reweight_iff_gt_dualBoundFixZero A b c i y hx₀
  rw [heq]
  exact exists_dualBoundFixZero_gt_iff A b c i (c ⬝ᵥ x₀)

/-- A box-slack witness for `x i = 0` against `x₀` exists if and only if the `x i = 1` branch is infeasible or has a minimum above `c ⬝ᵥ x₀`. -/
theorem exists_exclude_boxSlack_witness_iff [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : n)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ boxFeasible A b) :
    (∃ y : m → ℝ,
        EqualityOrbit.boxSlack (EqualityOrbit.reweight A c y) x₀ <
          EqualityOrbit.reweight A c y i) ↔
      (boxFeasibleFix A b i 1 = ∅ ∨
        ∃ x : n → ℝ, EqualityOrbit.IsOpt (boxFeasibleFix A b i 1) c x ∧ c ⬝ᵥ x₀ < c ⬝ᵥ x) := by
  have heq :
      (∃ y : m → ℝ,
          EqualityOrbit.boxSlack (EqualityOrbit.reweight A c y) x₀ <
            EqualityOrbit.reweight A c y i) ↔
        ∃ y : m → ℝ, c ⬝ᵥ x₀ < dualBoundFixOne A b c i y :=
    exists_congr fun y => boxSlack_lt_reweight_iff_gt_dualBoundFixOne A b c i y hx₀
  rw [heq]
  exact exists_dualBoundFixOne_gt_iff A b c i (c ⬝ᵥ x₀)

end CoordinateFixing

end BoxOrbit

#print axioms BoxOrbit.sub_dualBound_eq_boxSlack
#print axioms BoxOrbit.dualBound_le
#print axioms BoxOrbit.exists_dualBound_gt_iff
#print axioms BoxOrbit.exists_dualBound_gt_iff_empty_or_min_gt
#print axioms BoxOrbit.exists_dualBound_eq_min
#print axioms BoxOrbit.isOpt_boxFeasible_iff_exists_zero_boxSlack
#print axioms BoxOrbit.exists_dualBoundFixZero_eq_min
#print axioms BoxOrbit.exists_dualBoundFixOne_eq_min
#print axioms BoxOrbit.exists_dualBoundFixZero_gt_iff
#print axioms BoxOrbit.exists_dualBoundFixOne_gt_iff
#print axioms BoxOrbit.exists_fixOne_boxSlack_witness_iff
#print axioms BoxOrbit.exists_exclude_boxSlack_witness_iff
