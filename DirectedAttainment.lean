import DirectedMinimum
import DirectedNPlus
import SquareCompact

/-!
# Attainment for Directed Hierarchies

Each finite hierarchy has a compact witness set. Thus, each positive arc objective has a minimum.
-/

namespace DirectedGap

open Finset Set Localizing LiteralLifting SubtourSquares Matrix

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The first moments of a directed SA witness give a balanced point. -/
theorem DirectedSA.atbal {t : ℕ} {y : Finset (V × V) → ℝ} (h : DirectedSA t y) :
    ATbal 1 (fun u v ↦ y {(u, v)}) := by
  have ht := (h.tests ∅ [] (by simp)).1
  simpa [eval, h.normalized] using ht

/-- The first moments of a positive-order directed SOS witness give a balanced point. -/
theorem DirectedSOS.atbal {d : ℕ} (_hd : 1 ≤ d) {y : Finset (V × V) → ℝ}
    (h : DirectedSOS d y) : ATbal 1 (fun u v ↦ y {(u, v)}) := by
  have hbox (u v : V) : 0 ≤ y {(u, v)} ∧ y {(u, v)} ≤ 1 := by
    constructor
    · have hp := psd_nonneg (h.lower_box (u, v)) (S := ∅) (by simp)
      simpa [h.normalized] using hp
    · have hp := psd_nonneg (h.upper_box (u, v)) (S := ∅) (by simp)
      simpa [h.normalized] using hp
  have hout (f : V → Bool) (hf : ∃ u v, f u ≠ f v) :
      1 ≤ outMass f (fun u v ↦ y {(u, v)}) := by
    have hp := psd_nonneg (h.cuts f hf) (S := ∅) (by simp)
    simpa [outMass, h.normalized] using hp
  constructor
  · norm_num
  · exact hbox
  · intro u
    simpa using (h.degree ∅ (by simp) u).1
  · intro u
    have ho := (h.degree ∅ (by simp) u).2.1
    have hi := (h.degree ∅ (by simp) u).2.2
    simpa using ho.trans hi.symm
  · exact hout
  · intro f hf
    have hn := hout (fun u ↦ !f u) (by
      obtain ⟨a, b, hab⟩ := hf
      exact ⟨a, b, fun heq ↦ hab (by simpa using congrArg Bool.not heq)⟩)
    have heq : outMass (fun u ↦ !f u) (fun u v ↦ y {(u, v)}) =
        ∑ u, ∑ v, if f u = false ∧ f v = true then y {(u, v)} else 0 := by
      unfold outMass
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      cases hu : f u <;> cases hv : f v <;> simp [hu, hv]
    rwa [heq] at hn

omit [DecidableEq V] in
/-- Each `NPlus` point satisfies its balanced base constraints. -/
theorem NPlus.atbal {t : ℕ} {q : ℝ} {x : V → V → ℝ} (h : NPlus t q x) :
    ATbal q x := by
  cases t with
  | zero => exact h.1
  | succ t => exact h.1.1

private theorem objective_pos [Nontrivial V] (c : V → V → ℝ)
    (h0 : ∀ u, c u u = 0) (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    {x : V → V → ℝ} (hx : ATbal 1 x) :
    0 < ∑ u, ∑ v, c u v * x u v := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let f : V → Bool := fun u ↦ decide (u = a)
  have hf : ∃ u v, f u ≠ f v := ⟨a, b, by simp [f, hab, Ne.symm hab]⟩
  have hcut := hx.outCut f hf
  have hdom : outMass f x ≤ ∑ u, ∑ v, c u v * x u v := by
    unfold outMass
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    by_cases huv : u = v
    · subst v
      simp [h0, hx.loop]
    · have hp : 0 ≤ c u v * x u v :=
        mul_nonneg (le_trans zero_le_one (h1 u v huv)) (hx.box u v).1
      by_cases hfuv : f u = true ∧ f v = false
      · simp [hfuv]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (h1 u v huv) (hx.box u v).1
      · simp [hfuv, hp]
  exact (lt_of_lt_of_le zero_lt_one hcut).trans_le hdom

omit [Fintype V] in
private theorem continuous_eval_moment (U : Finset (V × V)) (N : List (V × V)) :
    Continuous (fun y : Finset (V × V) → ℝ ↦ eval y U N) := by
  induction N generalizing U with
  | nil => exact continuous_apply U
  | cons e N ih =>
      simp only [eval]
      exact (ih U).sub (ih (insert e U))

private theorem isClosed_forall {X Ι : Type*} [TopologicalSpace X]
    (p : X → Ι → Prop) (hp : ∀ i, IsClosed {x | p x i}) :
    IsClosed {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext; simp]
  exact isClosed_iInter hp

omit [DecidableEq V] in
private theorem isClosed_atbal_preimage {X : Type*} [TopologicalSpace X]
    (q : X → ℝ) (x : X → V → V → ℝ)
    (hq : Continuous q) (hx : Continuous x) : IsClosed {z | ATbal (q z) (x z)} := by
  let S₀ : Set X := {z | 0 ≤ q z}
  let Sbox : Set X := ⋂ u, ⋂ v, {z | 0 ≤ x z u v} ∩ {z | x z u v ≤ q z}
  let Sloop : Set X := ⋂ u, {z | x z u u = 0}
  let Sbalance : Set X := ⋂ u, {z | (∑ v, x z u v) = ∑ v, x z v u}
  let Sout : Set X := ⋂ f : V → Bool, ⋂ _h : ∃ u v, f u ≠ f v,
    {z | q z ≤ ∑ u, ∑ v, if f u = true ∧ f v = false then x z u v else 0}
  let Sin : Set X := ⋂ f : V → Bool, ⋂ _h : ∃ u v, f u ≠ f v,
    {z | q z ≤ ∑ u, ∑ v, if f u = false ∧ f v = true then x z u v else 0}
  let S := S₀ ∩ (Sbox ∩ (Sloop ∩ (Sbalance ∩ (Sout ∩ Sin))))
  have hEq : {z | ATbal (q z) (x z)} = S := by
    ext z
    simp only [S, S₀, Sbox, Sloop, Sbalance, Sout, Sin, mem_inter_iff, mem_iInter,
      mem_setOf_eq]
    constructor
    · intro h
      exact ⟨h.nonneg_q, fun u v ↦ h.box u v, h.loop, h.balance, h.outCut, h.inCut⟩
    · intro h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  rw [hEq]
  have hxuv (u v : V) : Continuous (fun z ↦ x z u v) :=
    (continuous_apply v).comp ((continuous_apply u).comp hx)
  have hsum (f : V → Bool) (a b : Bool) :
      Continuous (fun z ↦ ∑ u, ∑ v, if f u = a ∧ f v = b then x z u v else 0) := by
    apply continuous_finset_sum
    intro u _
    apply continuous_finset_sum
    intro v _
    by_cases h : f u = a ∧ f v = b
    · simpa [h] using hxuv u v
    · simpa [h] using (continuous_const : Continuous fun _z : X ↦ (0 : ℝ))
  have hbalance (u : V) : Continuous (fun z ↦ ∑ v, x z u v) := by
    apply continuous_finset_sum
    intro v _
    exact hxuv u v
  have hbalance' (u : V) : Continuous (fun z ↦ ∑ v, x z v u) := by
    apply continuous_finset_sum
    intro v _
    exact hxuv v u
  exact (isClosed_le continuous_const hq).inter
    ((isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
      (isClosed_le continuous_const (hxuv u v)).inter (isClosed_le (hxuv u v) hq)).inter
    ((isClosed_iInter fun u ↦ isClosed_eq (hxuv u u) continuous_const).inter
    ((isClosed_iInter fun u ↦ isClosed_eq (hbalance u) (hbalance' u)).inter
    ((isClosed_iInter fun f ↦ isClosed_iInter fun _h ↦ isClosed_le hq (hsum f true false)).inter
      (isClosed_iInter fun f ↦ isClosed_iInter fun _h ↦ isClosed_le hq (hsum f false true))))))

private theorem isClosed_directedSA (t : ℕ) :
    IsClosed {y : Finset (V × V) → ℝ | DirectedSA t y} := by
  let norm := {y : Finset (V × V) → ℝ | y ∅ = 1}
  let trunc := {y : Finset (V × V) → ℝ | ∀ U, t + 1 < U.card → y U = 0}
  let tests := {y : Finset (V × V) → ℝ | ∀ U N, U.card + N.length ≤ t →
    let q := eval y U N
    let x := fun u v ↦ eval y (insert (u, v) U) N
    ATbal q x ∧ (∀ u, (∑ v, x u v) = q) ∧ (∀ v, (∑ u, x u v) = q)}
  have hn : IsClosed norm := isClosed_eq (continuous_apply ∅) continuous_const
  have ht : IsClosed trunc := by
    apply isClosed_forall
    intro U
    by_cases hU : t + 1 < U.card
    · simp only [hU, true_implies]
      exact isClosed_eq (continuous_apply U) continuous_const
    · simp [hU]
  have hs : IsClosed tests := by
    apply isClosed_forall
    intro U
    apply isClosed_forall
    intro N
    by_cases hUN : U.card + N.length ≤ t
    · simp only [hUN, true_implies]
      let q : (Finset (V × V) → ℝ) → ℝ := fun y ↦ eval y U N
      let x : (Finset (V × V) → ℝ) → V → V → ℝ :=
        fun y u v ↦ eval y (insert (u, v) U) N
      have hxcont : Continuous x := by
        apply continuous_pi
        intro u
        apply continuous_pi
        intro v
        exact continuous_eval_moment (insert (u, v) U) N
      apply (isClosed_atbal_preimage q x (continuous_eval_moment U N) hxcont).inter
      apply (isClosed_forall (fun y u ↦ (∑ v, x y u v) = q y)
        (fun u ↦ isClosed_eq (by
          apply continuous_finset_sum
          intro v _
          exact continuous_eval_moment (insert (u, v) U) N)
          (continuous_eval_moment U N))).inter
      apply isClosed_forall
      intro v
      exact isClosed_eq (by
        apply continuous_finset_sum
        intro u _
        exact continuous_eval_moment (insert (u, v) U) N)
        (continuous_eval_moment U N)
    · simp [hUN]
  have hEq : {y : Finset (V × V) → ℝ | DirectedSA t y} = norm ∩ trunc ∩ tests := by
    ext y
    simp only [norm, trunc, tests, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      exact ⟨⟨h.normalized, h.truncated⟩, h.tests⟩
    · rintro ⟨⟨hn', ht'⟩, hs'⟩
      exact ⟨hn', ht', hs'⟩
  rw [hEq]
  exact (hn.inter ht).inter hs

private theorem DirectedSA.moment_box {t : ℕ} {y : Finset (V × V) → ℝ}
    (h : DirectedSA t y) (U : Finset (V × V)) : 0 ≤ y U ∧ y U ≤ 1 := by
  induction U using Finset.induction with
  | empty => simp [h.normalized]
  | @insert e U he ih =>
      by_cases hcard : t + 1 < (insert e U).card
      · rw [h.truncated _ hcard]
        norm_num
      · have hUt : U.card ≤ t := by
          rw [card_insert_of_not_mem he] at hcard
          omega
        have hb := ((h.tests U [] (by simpa using hUt)).1.box e.1 e.2)
        simpa [eval, he] using ⟨hb.1, hb.2.trans ih.2⟩

private def saWitnesses (t : ℕ) : Set (Finset (V × V) → ℝ) :=
  {y | DirectedSA t y ∧ ∀ U, |y U| ≤ 1}

private theorem isCompact_saWitnesses (t : ℕ) : IsCompact (saWitnesses (V := V) t) := by
  have hc : IsClosed (saWitnesses (V := V) t) := (isClosed_directedSA t).inter (by
    apply isClosed_forall
    intro U
    exact isClosed_le (continuous_abs.comp (continuous_apply U)) continuous_const)
  have hb : Bornology.IsBounded (saWitnesses (V := V) t) := by
    apply (Bornology.IsBounded.pi fun _ : Finset (V × V) ↦ isCompact_Icc.isBounded).subset
    intro y hy
    rw [Set.mem_pi]
    intro U _
    exact abs_le.mp (hy.2 U)
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩

/-- A directed SA system with a witness has a positive minimum. -/
theorem DirectedSA.minimum [Nontrivial V] (t : ℕ) (c : V → V → ℝ)
    (h0 : ∀ u, c u u = 0) (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    (hex : ∃ y : Finset (V × V) → ℝ, DirectedSA t y) :
    ∃ y, DirectedSA t y ∧ 0 < (∑ u, ∑ v, c u v * y {(u, v)}) ∧
      ∀ z, DirectedSA t z →
        (∑ u, ∑ v, c u v * y {(u, v)}) ≤ ∑ u, ∑ v, c u v * z {(u, v)} := by
  let obj : (Finset (V × V) → ℝ) → ℝ := fun y ↦ ∑ u, ∑ v, c u v * y {(u, v)}
  obtain ⟨y₀, hy₀⟩ := hex
  have hmem₀ : y₀ ∈ saWitnesses (V := V) t := ⟨hy₀, fun U ↦ by
    rw [abs_le]
    have hb := hy₀.moment_box U
    exact ⟨by linarith [hb.1], hb.2⟩⟩
  obtain ⟨y, hy, hmin⟩ := (isCompact_saWitnesses (V := V) t).exists_isMinOn
    ⟨y₀, hmem₀⟩ (by fun_prop : Continuous obj).continuousOn
  refine ⟨y, hy.1, objective_pos c h0 h1 hy.1.atbal, ?_⟩
  intro z hz
  exact hmin ⟨hz, fun U ↦ by
    rw [abs_le]
    have hb := hz.moment_box U
    exact ⟨by linarith [hb.1], hb.2⟩⟩

private theorem isClosed_psd_preimage {X E : Type*} [TopologicalSpace X] [DecidableEq E]
    (k : ℕ) (M : X → Finset E → ℝ) (hM : ∀ U, Continuous fun x ↦ M x U) :
    IsClosed {x | PSD k (M x)} := by
  rw [show {x | PSD k (M x)} =
      ⋂ (n : ℕ) (S : Fin n → Finset E) (a : Fin n → ℝ),
        {x | (∀ i, (S i).card ≤ k) →
          0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * M x (S i ∪ S j)} by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    exact psd_iff_fin k (M x)]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun S ↦ isClosed_iInter fun a ↦ ?_
  by_cases hS : ∀ i, (S i).card ≤ k
  · simp only [hS, forall_const, true_implies]
    apply isClosed_le continuous_const
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact continuous_const.mul (hM (S i ∪ S j))
  · simp [hS]

private theorem isClosed_directedSOS (d : ℕ) :
    IsClosed {y : Finset (V × V) → ℝ | DirectedSOS d y} := by
  let norm := {y : Finset (V × V) → ℝ | y ∅ = 1}
  let trunc := {y : Finset (V × V) → ℝ | ∀ U, 2 * d < U.card → y U = 0}
  let psd := {y : Finset (V × V) → ℝ | PSD d y}
  let lower := {y : Finset (V × V) → ℝ | ∀ e, PSD (d - 1) fun U ↦ y (insert e U)}
  let upper := {y : Finset (V × V) → ℝ |
    ∀ e, PSD (d - 1) fun U ↦ y U - y (insert e U)}
  let degree := {y : Finset (V × V) → ℝ | ∀ U, U.card ≤ 2 * d - 1 → ∀ u,
    y (insert (u, u) U) = 0 ∧ (∑ v, y (insert (u, v) U)) = y U ∧
      (∑ v, y (insert (v, u) U)) = y U}
  let cuts := {y : Finset (V × V) → ℝ | ∀ f : V → Bool,
    (∃ u v, f u ≠ f v) → PSD (d - 1) fun U ↦
      outMass f (fun u v ↦ y (insert (u, v) U)) - y U}
  have hn : IsClosed norm := isClosed_eq (continuous_apply ∅) continuous_const
  have ht : IsClosed trunc := by
    apply isClosed_forall
    intro U
    by_cases hU : 2 * d < U.card
    · simp only [hU, true_implies]
      exact isClosed_eq (continuous_apply U) continuous_const
    · simp [hU]
  have hp : IsClosed psd := isClosed_psd_preimage d (fun y ↦ y) fun U ↦ continuous_apply U
  have hl : IsClosed lower := by
    apply isClosed_forall
    intro e
    exact isClosed_psd_preimage (d - 1)
      (fun (y : Finset (V × V) → ℝ) U ↦ y (insert e U))
      (fun U ↦ continuous_apply _)
  have hu : IsClosed upper := by
    apply isClosed_forall
    intro e
    exact isClosed_psd_preimage (d - 1)
      (fun (y : Finset (V × V) → ℝ) U ↦ y U - y (insert e U))
      (fun U ↦ (continuous_apply U).sub (continuous_apply _))
  have hdg : IsClosed degree := by
    apply isClosed_forall
    intro U
    by_cases hU : U.card ≤ 2 * d - 1
    · simp only [hU, true_implies]
      apply isClosed_forall
      intro u
      exact (isClosed_eq (continuous_apply _) continuous_const).inter
        ((isClosed_eq (by fun_prop) (continuous_apply U)).inter
          (isClosed_eq (by fun_prop) (continuous_apply U)))
    · simp [hU]
  have hc : IsClosed cuts := by
    apply isClosed_forall
    intro f
    by_cases hf : ∃ u v, f u ≠ f v
    · simp only [hf, true_implies]
      exact isClosed_psd_preimage (d - 1)
        (fun (y : Finset (V × V) → ℝ) U ↦
          outMass f (fun u v ↦ y (insert (u, v) U)) - y U)
        (fun U ↦ by
          apply Continuous.sub
          · unfold outMass
            apply continuous_finset_sum
            intro u _
            apply continuous_finset_sum
            intro v _
            by_cases huv : f u = true ∧ f v = false
            · simpa [huv] using (continuous_apply (insert (u, v) U))
            · simpa [huv] using
                (continuous_const : Continuous fun _y : Finset (V × V) → ℝ ↦ (0 : ℝ))
          · exact continuous_apply U)
    · simp [hf]
  have hEq : {y : Finset (V × V) → ℝ | DirectedSOS d y} =
      norm ∩ trunc ∩ psd ∩ lower ∩ upper ∩ degree ∩ cuts := by
    ext y
    simp only [norm, trunc, psd, lower, upper, degree, cuts, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨⟨h.normalized, h.truncated⟩, h.psd⟩, h.lower_box⟩, h.upper_box⟩,
        h.degree⟩, h.cuts⟩
    · rintro ⟨⟨⟨⟨⟨⟨hn', ht'⟩, hp'⟩, hl'⟩, hu'⟩, hd'⟩, hc'⟩
      exact ⟨hn', ht', hp', hl', hu', hd', hc'⟩
  rw [hEq]
  exact (((((hn.inter ht).inter hp).inter hl).inter hu).inter hdg).inter hc

private theorem DirectedSOS.moment_box {d : ℕ} {y : Finset (V × V) → ℝ}
    (h : DirectedSOS d y) (U : Finset (V × V)) : |y U| ≤ 1 := by
  by_cases hU : U.card ≤ 2 * d
  · simpa [h.normalized] using h.psd.abs_le_empty hU
  · rw [h.truncated U (by omega)]
    norm_num

private def sosWitnesses (d : ℕ) : Set (Finset (V × V) → ℝ) :=
  {y | DirectedSOS d y ∧ ∀ U, |y U| ≤ 1}

private theorem isCompact_sosWitnesses (d : ℕ) : IsCompact (sosWitnesses (V := V) d) := by
  have hc : IsClosed (sosWitnesses (V := V) d) := (isClosed_directedSOS d).inter (by
    apply isClosed_forall
    intro U
    exact isClosed_le (continuous_abs.comp (continuous_apply U)) continuous_const)
  have hpibox : Bornology.IsBounded
      (Set.univ.pi fun _ : Finset (V × V) ↦ Set.Icc (-1 : ℝ) 1) :=
    Bornology.IsBounded.pi fun _ ↦ isCompact_Icc.isBounded
  have hb : Bornology.IsBounded (sosWitnesses (V := V) d) := by
    refine hpibox.subset ?_
    intro y hy
    rw [Set.mem_pi]
    intro U _
    exact abs_le.mp (hy.2 U)
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩

/-- A directed SOS system with a witness has a positive minimum. -/
theorem DirectedSOS.minimum [Nontrivial V] (d : ℕ) (hd : 1 ≤ d) (c : V → V → ℝ)
    (h0 : ∀ u, c u u = 0) (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    (hex : ∃ y : Finset (V × V) → ℝ, DirectedSOS d y) :
    ∃ y, DirectedSOS d y ∧ 0 < (∑ u, ∑ v, c u v * y {(u, v)}) ∧
      ∀ z, DirectedSOS d z →
        (∑ u, ∑ v, c u v * y {(u, v)}) ≤ ∑ u, ∑ v, c u v * z {(u, v)} := by
  let obj : (Finset (V × V) → ℝ) → ℝ := fun y ↦ ∑ u, ∑ v, c u v * y {(u, v)}
  obtain ⟨y₀, hy₀⟩ := hex
  have hmem₀ : y₀ ∈ sosWitnesses (V := V) d := ⟨hy₀, hy₀.moment_box⟩
  obtain ⟨y, hy, hmin⟩ := (isCompact_sosWitnesses (V := V) d).exists_isMinOn
    ⟨y₀, hmem₀⟩ (by fun_prop : Continuous obj).continuousOn
  refine ⟨y, hy.1, objective_pos c h0 h1 (hy.1.atbal hd), ?_⟩
  intro z hz
  exact hmin ⟨hz, hz.moment_box⟩

private abbrev NPoint (V : Type) := ℝ × (V → V → ℝ)
private abbrev NMatrix (V : Type) := Option (V × V) → Option (V × V) → ℝ

private def nplusSet (t : ℕ) : Set (NPoint V) :=
  {p | NPlus t p.1 p.2 ∧ p.1 ∈ Set.Icc (0 : ℝ) 1}

private def nplusStepSet (t : ℕ) : Set (NPoint V × NMatrix V) :=
  {z | let q := z.1.1
       let x := z.1.2
       let M := z.2
       q ∈ Set.Icc (0 : ℝ) 1 ∧ NPlus 0 q x ∧ Matrix.PosSemidef M ∧
       (∀ i j, M i j = M j i) ∧ M none none = q ∧
       (∀ u v, M none (some (u, v)) = x u v) ∧
       (∀ u v, M (some (u, v)) (some (u, v)) = x u v) ∧
       ∀ u v,
         (x u v, fun a b ↦ M (some (u, v)) (some (a, b))) ∈ nplusSet t ∧
         (q - x u v, fun a b ↦ x a b - M (some (u, v)) (some (a, b))) ∈ nplusSet t}

private theorem isClosed_posSemidef_preimage {X I : Type*} [TopologicalSpace X]
    [Fintype I] (M : X → Matrix I I ℝ) (hM : ∀ i j, Continuous fun x ↦ M x i j) :
    IsClosed {x | (M x).PosSemidef} := by
  let herm := {x | ∀ i j, M x i j = M x j i}
  let quad := {x | ∀ a : I → ℝ, 0 ≤ ∑ i, ∑ j, a i * M x i j * a j}
  have hh : IsClosed herm := by
    apply isClosed_forall
    intro i
    apply isClosed_forall
    intro j
    exact isClosed_eq (hM i j) (hM j i)
  have hq : IsClosed quad := by
    apply isClosed_forall
    intro a
    apply isClosed_le continuous_const
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact (continuous_const.mul (hM i j)).mul continuous_const
  have hEq : {x | (M x).PosSemidef} = herm ∩ quad := by
    ext x
    simp only [herm, quad, mem_setOf_eq, mem_inter_iff, Matrix.PosSemidef,
      Matrix.IsHermitian, conjTranspose_apply, star_trivial, dotProduct, Matrix.mulVec]
    constructor
    · rintro ⟨hs, hp⟩
      refine ⟨?_, ?_⟩
      · intro i j
        simpa using (congrFun (congrFun hs i) j).symm
      · intro a
        convert hp a using 1
        apply sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        ring
    · rintro ⟨hs, hp⟩
      constructor
      · ext i j
        simp [conjTranspose_apply, star_trivial, hs j i]
      · intro a
        convert hp a using 1
        apply sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        ring
  rw [hEq]
  exact hh.inter hq

omit [DecidableEq V] in
private theorem isClosed_nplus_zero : IsClosed (nplusSet (V := V) 0) := by
  let q : NPoint V → ℝ := Prod.fst
  let x : NPoint V → V → V → ℝ := Prod.snd
  have hq : Continuous q := continuous_fst
  have hx : Continuous x := continuous_snd
  have hat : IsClosed {p : NPoint V | ATbal p.1 p.2} :=
    isClosed_atbal_preimage q x hq hx
  have hout : IsClosed {p : NPoint V | ∀ u, (∑ v, p.2 u v) = p.1} := by
    apply isClosed_forall
    intro u
    exact isClosed_eq (by fun_prop) hq
  have hin : IsClosed {p : NPoint V | ∀ v, (∑ u, p.2 u v) = p.1} := by
    apply isClosed_forall
    intro v
    exact isClosed_eq (by fun_prop) hq
  have hinterval : IsClosed {p : NPoint V | p.1 ∈ Set.Icc (0 : ℝ) 1} :=
    (isClosed_le continuous_const hq).inter (isClosed_le hq continuous_const)
  have hEq : nplusSet (V := V) 0 =
      {p | ATbal p.1 p.2} ∩ {p | ∀ u, (∑ v, p.2 u v) = p.1} ∩
        {p | ∀ v, (∑ u, p.2 u v) = p.1} ∩ {p | p.1 ∈ Set.Icc (0 : ℝ) 1} := by
    ext p
    simp [nplusSet, NPlus, and_assoc]
  rw [hEq]
  exact ((hat.inter hout).inter hin).inter hinterval

omit [DecidableEq V] in
private theorem nplusStep_closed {t : ℕ} (hcompact : IsCompact (nplusSet (V := V) t)) :
    IsClosed (nplusStepSet (V := V) t) := by
  have hrec : IsClosed {z : NPoint V × NMatrix V | ∀ u v,
      (z.1.2 u v, fun a b ↦ z.2 (some (u, v)) (some (a, b))) ∈ nplusSet t ∧
      (z.1.1 - z.1.2 u v,
        fun a b ↦ z.1.2 a b - z.2 (some (u, v)) (some (a, b))) ∈ nplusSet t} := by
    apply isClosed_forall
    intro u
    apply isClosed_forall
    intro v
    exact (hcompact.isClosed.preimage (by fun_prop)).inter
      (hcompact.isClosed.preimage (by fun_prop))
  have hinterval : IsClosed {z : NPoint V × NMatrix V | z.1.1 ∈ Set.Icc (0 : ℝ) 1} :=
    (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hbase : IsClosed {z : NPoint V × NMatrix V | NPlus 0 z.1.1 z.1.2} := by
    have hat : IsClosed {z : NPoint V × NMatrix V | ATbal z.1.1 z.1.2} :=
      isClosed_atbal_preimage (fun z : NPoint V × NMatrix V ↦ z.1.1)
        (fun z : NPoint V × NMatrix V ↦ z.1.2) (by fun_prop) (by fun_prop)
    have hout : IsClosed {z : NPoint V × NMatrix V |
        ∀ u, (∑ v, z.1.2 u v) = z.1.1} := by
      apply isClosed_forall
      intro u
      exact isClosed_eq (by fun_prop) (by fun_prop)
    have hin : IsClosed {z : NPoint V × NMatrix V |
        ∀ v, (∑ u, z.1.2 u v) = z.1.1} := by
      apply isClosed_forall
      intro v
      exact isClosed_eq (by fun_prop) (by fun_prop)
    change IsClosed ({z : NPoint V × NMatrix V | ATbal z.1.1 z.1.2} ∩
      ({z : NPoint V × NMatrix V | ∀ u, (∑ v, z.1.2 u v) = z.1.1} ∩
        {z : NPoint V × NMatrix V | ∀ v, (∑ u, z.1.2 u v) = z.1.1}))
    exact hat.inter (hout.inter hin)
  have hpsd : IsClosed {z : NPoint V × NMatrix V | Matrix.PosSemidef z.2} :=
    isClosed_posSemidef_preimage (fun z : NPoint V × NMatrix V ↦ z.2)
      (fun i j ↦ by fun_prop)
  have hsymm : IsClosed {z : NPoint V × NMatrix V | ∀ i j, z.2 i j = z.2 j i} := by
    apply isClosed_forall
    intro i
    apply isClosed_forall
    intro j
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hnone : IsClosed {z : NPoint V × NMatrix V | z.2 none none = z.1.1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have htop : IsClosed {z : NPoint V × NMatrix V |
      ∀ u v, z.2 none (some (u, v)) = z.1.2 u v} := by
    apply isClosed_forall
    intro u
    apply isClosed_forall
    intro v
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hdiag : IsClosed {z : NPoint V × NMatrix V |
      ∀ u v, z.2 (some (u, v)) (some (u, v)) = z.1.2 u v} := by
    apply isClosed_forall
    intro u
    apply isClosed_forall
    intro v
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hEq : nplusStepSet (V := V) t =
      {z | z.1.1 ∈ Set.Icc (0 : ℝ) 1} ∩ {z | NPlus 0 z.1.1 z.1.2} ∩
        {z | Matrix.PosSemidef z.2} ∩ {z | ∀ i j, z.2 i j = z.2 j i} ∩
        {z | z.2 none none = z.1.1} ∩
        {z | ∀ u v, z.2 none (some (u, v)) = z.1.2 u v} ∩
        {z | ∀ u v, z.2 (some (u, v)) (some (u, v)) = z.1.2 u v} ∩
        {z | ∀ u v,
          (z.1.2 u v, fun a b ↦ z.2 (some (u, v)) (some (a, b))) ∈ nplusSet t ∧
          (z.1.1 - z.1.2 u v,
            fun a b ↦ z.1.2 a b - z.2 (some (u, v)) (some (a, b))) ∈ nplusSet t} := by
    ext z
    simp [nplusStepSet, and_assoc]
  rw [hEq]
  have h01 := hinterval.inter hbase
  have h02 := h01.inter hpsd
  have h03 := h02.inter hsymm
  have h04 := h03.inter hnone
  have h05 := h04.inter htop
  have h06 := h05.inter hdiag
  exact h06.inter hrec

omit [DecidableEq V] in
private theorem nplusStep_bounded {t : ℕ} :
    Bornology.IsBounded (nplusStepSet (V := V) t :
      Set (NPoint V × (Option (V × V) → Option (V × V) → ℝ))) := by
  let pointBox : Set (NPoint V) := Set.Icc (0 : ℝ) 1 ×ˢ
    (Set.univ.pi fun _ : V ↦ Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1)
  let matrixBox : Set (NMatrix V) := Set.univ.pi fun _ : Option (V × V) ↦
    Set.univ.pi fun _ : Option (V × V) ↦ Set.Icc (0 : ℝ) 1
  have hp : Bornology.IsBounded pointBox := isCompact_Icc.isBounded.prod
    (Bornology.IsBounded.pi fun _ ↦ Bornology.IsBounded.pi fun _ ↦ isCompact_Icc.isBounded)
  have hm : Bornology.IsBounded matrixBox :=
    Bornology.IsBounded.pi fun _ ↦ Bornology.IsBounded.pi fun _ ↦ isCompact_Icc.isBounded
  apply (hp.prod hm).subset
  intro z hz
  rcases hz with ⟨hq, hbase, _hpsd, hsymm, hnone, htop, _hdiag, hrec⟩
  constructor
  · constructor
    · exact hq
    · rw [Set.mem_pi]
      intro u _
      rw [Set.mem_pi]
      intro v _
      have hb := hbase.atbal.box u v
      exact ⟨hb.1, hb.2.trans hq.2⟩
  · rw [Set.mem_pi]
    intro i _
    rw [Set.mem_pi]
    intro j _
    rcases i with _ | e <;> rcases j with _ | f
    · simpa [hnone] using hq
    · rw [htop]
      have hb := hbase.atbal.box f.1 f.2
      exact ⟨hb.1, hb.2.trans hq.2⟩
    · rw [hsymm, htop]
      have hb := hbase.atbal.box e.1 e.2
      exact ⟨hb.1, hb.2.trans hq.2⟩
    · have hr := (hrec e.1 e.2).1.1.atbal.box f.1 f.2
      have hb := hbase.atbal.box e.1 e.2
      exact ⟨hr.1, hr.2.trans (hb.2.trans hq.2)⟩

omit [DecidableEq V] in
private theorem isCompact_nplusSet : ∀ t : ℕ, IsCompact (nplusSet (V := V) t) := by
  intro t
  induction t with
  | zero =>
      have hc := isClosed_nplus_zero (V := V)
      have hb : Bornology.IsBounded (nplusSet (V := V) 0) := by
        let box : Set (NPoint V) := Set.Icc (0 : ℝ) 1 ×ˢ
          (Set.univ.pi fun _ : V ↦ Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1)
        apply (isCompact_Icc.isBounded.prod
          (Bornology.IsBounded.pi fun _ ↦ Bornology.IsBounded.pi fun _ ↦
            isCompact_Icc.isBounded)).subset
        intro p hp
        exact ⟨hp.2, by
          rw [Set.mem_pi]
          intro u _
          rw [Set.mem_pi]
          intro v _
          have hb := hp.1.atbal.box u v
          exact ⟨hb.1, hb.2.trans hp.2.2⟩⟩
      exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩
  | succ t ih =>
      have hc : IsCompact (nplusStepSet (V := V) t) :=
        Metric.isCompact_iff_isClosed_bounded.mpr
          ⟨nplusStep_closed ih, nplusStep_bounded (V := V) (t := t)⟩
      have himage := hc.image (show Continuous (fun z : NPoint V × NMatrix V ↦ z.1) by fun_prop)
      have hEq : nplusSet (V := V) (t + 1) =
          (fun z : NPoint V × NMatrix V ↦ z.1) '' nplusStepSet t := by
        ext p
        constructor
        · rintro ⟨hp, hq⟩
          rcases hp.2 with ⟨M, hM⟩
          refine ⟨(p, M), ?_, rfl⟩
          exact ⟨hq, hp.1, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1,
            fun u v ↦ ⟨⟨hM.2.2.2.2.2.1 u v, by
                have hb := hp.1.1.box u v
                exact ⟨hb.1, hb.2.trans hq.2⟩⟩,
              ⟨hM.2.2.2.2.2.2 u v, by
                have hb := hp.1.1.box u v
                exact ⟨sub_nonneg.mpr hb.2,
                  (sub_le_self p.1 hb.1).trans hq.2⟩⟩⟩⟩
        · rintro ⟨z, hz, rfl⟩
          rcases hz with ⟨hq, hbase, hpsd, hsymm, hnone, htop, hdiag, hrec⟩
          refine ⟨⟨hbase, z.2, hpsd, hsymm, hnone, htop, hdiag, ?_, ?_⟩, hq⟩
          · intro u v
            exact (hrec u v).1.1
          · intro u v
            exact (hrec u v).2.1
      rw [hEq]
      exact himage

/-- An `NPlus` system with a witness has a positive minimum. -/
theorem NPlus.minimum [Nontrivial V] (t : ℕ) (c : V → V → ℝ)
    (h0 : ∀ u, c u u = 0) (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    (hex : ∃ x : V → V → ℝ, NPlus t 1 x) :
    ∃ x, NPlus t 1 x ∧ 0 < (∑ u, ∑ v, c u v * x u v) ∧
      ∀ z, NPlus t 1 z →
        (∑ u, ∑ v, c u v * x u v) ≤ ∑ u, ∑ v, c u v * z u v := by
  let slice : Set (NPoint V) := nplusSet t ∩ {p | p.1 = 1}
  have hcompact : IsCompact slice := (isCompact_nplusSet (V := V) t).inter_right
    (isClosed_eq continuous_fst continuous_const)
  let obj : NPoint V → ℝ := fun p ↦ ∑ u, ∑ v, c u v * p.2 u v
  obtain ⟨x₀, hx₀⟩ := hex
  have hmem₀ : (1, x₀) ∈ slice := ⟨⟨hx₀, by norm_num⟩, rfl⟩
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn ⟨(1, x₀), hmem₀⟩
    (by fun_prop : Continuous obj).continuousOn
  have hpone : p.1 = 1 := hp.2
  refine ⟨p.2, ?_, ?_, ?_⟩
  · simpa [hpone] using hp.1.1
  · apply objective_pos c h0 h1
    simpa [hpone] using hp.1.1.atbal
  · intro z hz
    exact hmin (show (1, z) ∈ slice from ⟨⟨hz, by norm_num⟩, rfl⟩)

#print axioms DirectedSA.minimum
#print axioms DirectedSOS.minimum
#print axioms NPlus.minimum

end

end DirectedGap
