import BalancedProtection
import Mathlib.Topology.Order.Compact

/-!
Protected points have a positive minimum for each positive off-diagonal cost.
-/

namespace DirectedGap

open Finset Set

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem ATbal.add {q r : ℝ} {x y : V → V → ℝ}
    (hx : ATbal q x) (hy : ATbal r y) :
    ATbal (q + r) (fun u v ↦ x u v + y u v) where
  nonneg_q := add_nonneg hx.nonneg_q hy.nonneg_q
  box := fun u v ↦ ⟨add_nonneg (hx.box u v).1 (hy.box u v).1,
    add_le_add (hx.box u v).2 (hy.box u v).2⟩
  loop := by intro u; rw [hx.loop, hy.loop, add_zero]
  balance := by intro u; simp_rw [sum_add_distrib, hx.balance u, hy.balance u]
  outCut := by
    intro f hf
    have h₁ := hx.outCut f hf
    have h₂ := hy.outCut f hf
    calc
      q + r ≤ (∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0) +
          ∑ u, ∑ v, if f u = true ∧ f v = false then y u v else 0 := add_le_add h₁ h₂
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro u _
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        split <;> simp_all
  inCut := by
    intro f hf
    have h₁ := hx.inCut f hf
    have h₂ := hy.inCut f hf
    calc
      q + r ≤ (∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0) +
          ∑ u, ∑ v, if f u = false ∧ f v = true then y u v else 0 := add_le_add h₁ h₂
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro u _
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        split <;> simp_all

omit [DecidableEq V] in
/-- Each protected point is in the unit balanced cone. -/
theorem Protected.atbal [Nonempty V] {x : V → V → ℝ} (hx : Protected x) : ATbal 1 x := by
  obtain ⟨M, hsymm, _, htop, _, hplus, hminus⟩ := hx
  let u : V := Classical.choice inferInstance
  have h := (hplus u u).add (hminus u u)
  convert h using 1
  · ring
  · funext a b
    rw [htop]
    ring

private abbrev Index (V : Type) := Option (V × V)

private abbrev ProtectionMatrix (V : Type) := Index V → Index V → ℝ

private def topRow (M : ProtectionMatrix V) (u v : V) : ℝ := M none (some (u, v))

private def ValidMatrix (M : ProtectionMatrix V) : Prop :=
  (∀ i j, M i j = M j i) ∧ M none none = 1 ∧
  (∀ u v, M (some (u, v)) (some (u, v)) = topRow M u v) ∧
  (∀ u v, ATbal (topRow M u v) (fun a b ↦ M (some (u, v)) (some (a, b)))) ∧
  ∀ u v, ATbal (1 - topRow M u v)
    (fun a b ↦ topRow M a b - M (some (u, v)) (some (a, b)))

omit [DecidableEq V] in
private theorem validMatrix_protected {M : ProtectionMatrix V} (hM : ValidMatrix M) :
    Protected (topRow M) := by
  exact ⟨M, hM.1, hM.2.1, fun _ _ ↦ rfl, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩

omit [DecidableEq V] in
private theorem protected_validMatrix {x : V → V → ℝ} (hx : Protected x) :
    ∃ M : ProtectionMatrix V, ValidMatrix M ∧ topRow M = x := by
  obtain ⟨M, hsymm, hone, htop, hdiag, hplus, hminus⟩ := hx
  refine ⟨M, ?_, funext fun u ↦ funext fun v ↦ htop u v⟩
  exact ⟨hsymm, hone, fun u v ↦ (hdiag u v).trans (htop u v).symm,
    fun u v ↦ by simpa [topRow, htop] using hplus u v,
    fun u v ↦ by simpa [topRow, htop] using hminus u v⟩

omit [DecidableEq V] in
private theorem isClosed_atbal {T : Type} [TopologicalSpace T]
    (q : T → ℝ) (x : T → V → V → ℝ)
    (hq : Continuous q) (hx : Continuous x) : IsClosed {z | ATbal (q z) (x z)} := by
  let S₀ : Set T := {z | 0 ≤ q z}
  let Sbox : Set T := ⋂ u, ⋂ v, {z | 0 ≤ x z u v} ∩ {z | x z u v ≤ q z}
  let Sloop : Set T := ⋂ u, {z | x z u u = 0}
  let Sbalance : Set T := ⋂ u, {z | (∑ v, x z u v) = ∑ v, x z v u}
  let Sout : Set T := ⋂ f : V → Bool, ⋂ _h : ∃ u v, f u ≠ f v,
    {z | q z ≤ ∑ u, ∑ v, if f u = true ∧ f v = false then x z u v else 0}
  let Sin : Set T := ⋂ f : V → Bool, ⋂ _h : ∃ u v, f u ≠ f v,
    {z | q z ≤ ∑ u, ∑ v, if f u = false ∧ f v = true then x z u v else 0}
  let S := S₀ ∩ (Sbox ∩ (Sloop ∩ (Sbalance ∩ (Sout ∩ Sin))))
  have hS : {z | ATbal (q z) (x z)} = S := by
    ext z
    constructor
    · intro h
      simp only [S, S₀, Sbox, Sloop, Sbalance, Sout, Sin, mem_inter_iff, mem_iInter,
        mem_setOf_eq]
      exact ⟨h.nonneg_q, fun u v ↦ h.box u v, h.loop, h.balance, h.outCut, h.inCut⟩
    · intro h
      simp only [S, S₀, Sbox, Sloop, Sbalance, Sout, Sin, mem_inter_iff, mem_iInter,
        mem_setOf_eq] at h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  rw [hS]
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
    · simpa [h] using (continuous_const : Continuous fun _z : T ↦ (0 : ℝ))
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

omit [DecidableEq V] in
private theorem isClosed_validMatrix : IsClosed {M : ProtectionMatrix V | ValidMatrix M} := by
  let coord (i j : Index V) : ProtectionMatrix V → ℝ := fun M ↦ M i j
  have hcoord (i j : Index V) : Continuous (coord i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have htop : Continuous (fun M : ProtectionMatrix V ↦ topRow M) := by
    apply continuous_pi
    intro u
    apply continuous_pi
    intro v
    exact hcoord none (some (u, v))
  have hrow (u v : V) :
      Continuous (fun M : ProtectionMatrix V ↦ fun a b ↦ M (some (u, v)) (some (a, b))) := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    exact hcoord (some (u, v)) (some (a, b))
  have hminus (u v : V) : Continuous (fun M : ProtectionMatrix V ↦
      fun a b ↦ topRow M a b - M (some (u, v)) (some (a, b))) := by
    fun_prop
  let Ssymm : Set (ProtectionMatrix V) := ⋂ i, ⋂ j, {M | M i j = M j i}
  let Sone : Set (ProtectionMatrix V) := {M | M none none = 1}
  let Sdiag : Set (ProtectionMatrix V) :=
    ⋂ u, ⋂ v, {M | M (some (u, v)) (some (u, v)) = topRow M u v}
  let Splus : Set (ProtectionMatrix V) :=
    ⋂ u, ⋂ v, {M | ATbal (topRow M u v) (fun a b ↦ M (some (u, v)) (some (a, b)))}
  let Sminus : Set (ProtectionMatrix V) :=
    ⋂ u, ⋂ v, {M | ATbal (1 - topRow M u v)
      (fun a b ↦ topRow M a b - M (some (u, v)) (some (a, b)))}
  let S := Ssymm ∩ (Sone ∩ (Sdiag ∩ (Splus ∩ Sminus)))
  have hset : {M : ProtectionMatrix V | ValidMatrix M} = S := by
    ext M
    simp only [S, Ssymm, Sone, Sdiag, Splus, Sminus, ValidMatrix, mem_inter_iff,
      mem_iInter, mem_setOf_eq]
  rw [hset]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hcoord i j) (hcoord j i)).inter
    ((isClosed_eq (hcoord none none) continuous_const).inter
    ((isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
        isClosed_eq (hcoord (some (u, v)) (some (u, v)))
          ((continuous_apply v).comp ((continuous_apply u).comp htop))).inter
    ((isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
        isClosed_atbal _ _ ((continuous_apply v).comp ((continuous_apply u).comp htop)) (hrow u v)).inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
        isClosed_atbal _ _ (continuous_const.sub
          ((continuous_apply v).comp ((continuous_apply u).comp htop))) (hminus u v)))))

omit [DecidableEq V] in
private theorem validMatrix_mem_Icc [Nonempty V] {M : ProtectionMatrix V} (hM : ValidMatrix M) :
    M ∈ Set.Icc (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
  have htop := (validMatrix_protected hM).atbal
  constructor <;> intro i j
  · rcases i with _ | ⟨u, v⟩ <;> rcases j with _ | ⟨a, b⟩
    · simp [hM.2.1]
    · exact (htop.box a b).1
    · rw [hM.1]
      exact (htop.box u v).1
    · exact (hM.2.2.2.1 u v).box a b |>.1
  · rcases i with _ | ⟨u, v⟩ <;> rcases j with _ | ⟨a, b⟩
    · simp [hM.2.1]
    · exact (htop.box a b).2
    · rw [hM.1]
      exact (htop.box u v).2
    · exact (hM.2.2.2.1 u v).box a b |>.2.trans (htop.box u v).2

private def objective (c : V → V → ℝ) (M : ProtectionMatrix V) : ℝ :=
  ∑ u, ∑ v, c u v * topRow M u v

omit [DecidableEq V] in
private theorem continuous_objective (c : V → V → ℝ) : Continuous (objective c) := by
  unfold objective topRow
  fun_prop

private theorem objective_pos [Nontrivial V] (c : V → V → ℝ)
    (h0 : ∀ u, c u u = 0) (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    {x : V → V → ℝ} (hx : ATbal 1 x) : 0 < ∑ u, ∑ v, c u v * x u v := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let f : V → Bool := fun u ↦ decide (u = a)
  have hf : ∃ u v, f u ≠ f v := by
    refine ⟨a, b, ?_⟩
    simp [f, hab, Ne.symm hab]
  have hcut := hx.outCut f hf
  have hdom :
      (∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0) ≤
        ∑ u, ∑ v, c u v * x u v := by
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    by_cases huv : u = v
    · subst v
      simp [h0, hx.loop]
    · have hnonneg : 0 ≤ c u v * x u v :=
        mul_nonneg (le_trans zero_le_one (h1 u v huv)) (hx.box u v).1
      by_cases hfuv : f u = true ∧ f v = false
      · simp [hfuv]
        simpa using mul_le_mul_of_nonneg_right (h1 u v huv) (hx.box u v).1
      · simp [hfuv, hnonneg]
  linarith

/-- A protected point has the minimum positive cost. -/
theorem protected_minimum [Nontrivial V]
    (c : V → V → ℝ)
    (h0 : ∀ u, c u u = 0)
    (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    (hex : ∃ x : V → V → ℝ, Protected x) :
    ∃ x, Protected x ∧ 0 < (∑ u, ∑ v, c u v * x u v) ∧
      ∀ y, Protected y →
        (∑ u, ∑ v, c u v * x u v) ≤ ∑ u, ∑ v, c u v * y u v := by
  obtain ⟨x, hx⟩ := hex
  obtain ⟨M₀, hM₀, htop₀⟩ := protected_validMatrix hx
  let K : Set (ProtectionMatrix V) := {M | ValidMatrix M}
  have hKclosed : IsClosed K := isClosed_validMatrix
  have hKcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hKclosed (fun _ hM ↦ validMatrix_mem_Icc hM)
  have hKnonempty : K.Nonempty := ⟨M₀, hM₀⟩
  obtain ⟨M, hM, hmin⟩ := hKcompact.exists_isMinOn hKnonempty (continuous_objective c).continuousOn
  refine ⟨topRow M, validMatrix_protected hM,
    objective_pos c h0 h1 (validMatrix_protected hM).atbal, ?_⟩
  intro y hy
  obtain ⟨N, hN, htopN⟩ := protected_validMatrix hy
  simpa [objective, htopN] using hmin hN

#print axioms Protected.atbal
#print axioms protected_minimum

end

end DirectedGap
