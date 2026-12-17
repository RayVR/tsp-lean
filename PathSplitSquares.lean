import StandardSOS

/-!
Boolean path splitters give local sum-of-squares certificates for subtour cuts.
-/

namespace PathSplitSquares

open Finset

noncomputable section

/-- A degree filtration for real functions on a finite assignment space. -/
structure DegreeSystem (Ω : Type*) where
  space : ℕ → Submodule ℝ (Ω → ℝ)
  mono : Monotone space
  const_mem : ∀ c : ℝ, (fun _ => c) ∈ space 0
  mul_mem : ∀ {r s : ℕ} {f g : Ω → ℝ},
    f ∈ space r → g ∈ space s → f * g ∈ space (r + s)

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [LinearOrder V]

/-- The flow from color `s` to color `t`. -/
def flow (color : V → Bool) (s t : Bool) (x : V → V → Ω → ℝ) : Ω → ℝ :=
  fun ω => ∑ u : V, ∑ v : V, if color u = s ∧ color v = t then x u v ω else 0

/-- The total directed flow across a cut. -/
def directedCut (color : V → Bool) (x : V → V → Ω → ℝ) : Ω → ℝ :=
  flow color true false x + flow color false true x

/-- The standard unordered cut value of directed edge indicators. -/
def unorderedCut (color : V → Bool) (x : V → V → Ω → ℝ) : Ω → ℝ :=
  fun ω => ∑ e ∈ StandardSOS.cutEdges color,
    (x e.1.1 e.1.2 ω + x e.1.2 e.1.1 ω)

/-- The net outgoing flow at one vertex. -/
def divergence (x : V → V → Ω → ℝ) (u : V) : Ω → ℝ :=
  fun ω => (∑ v : V, x u v ω) - ∑ v : V, x v u ω

omit [Fintype Ω] [LinearOrder V] in
private theorem sum_divergence (color : V → Bool) (s : Bool)
    (x : V → V → Ω → ℝ) (ω : Ω) :
    (∑ u : V, if color u = s then divergence x u ω else 0) =
      flow color s (!s) x ω - flow color (!s) s x ω := by
  have hOut :
      (∑ u : V, if color u = s then ∑ v : V, x u v ω else 0) =
        ∑ u : V, ∑ v : V, if color u = s then x u v ω else 0 := by
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : color u = s <;> simp [hu]
  have hIn :
      (∑ u : V, if color u = s then ∑ v : V, x v u ω else 0) =
        ∑ u : V, ∑ v : V, if color v = s then x u v ω else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : color u = s <;> simp [hu]
  rw [show (∑ u : V, if color u = s then divergence x u ω else 0) =
      (∑ u : V, if color u = s then ∑ v : V, x u v ω else 0) -
        ∑ u : V, if color u = s then ∑ v : V, x v u ω else 0 by
      unfold divergence
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : color u = s <;> simp [hu]]
  rw [hOut, hIn]
  unfold flow
  calc
    (∑ u : V, ∑ v : V, if color u = s then x u v ω else 0) -
          (∑ u : V, ∑ v : V, if color v = s then x u v ω else 0) =
        ∑ u : V, ∑ v : V,
          ((if color u = s then x u v ω else 0) -
            (if color v = s then x u v ω else 0)) := by
      symm
      simp only [Finset.sum_sub_distrib]
    _ = ∑ u : V, ∑ v : V,
        ((if color u = s ∧ color v = !s then x u v ω else 0) -
          (if color u = !s ∧ color v = s then x u v ω else 0)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      cases s <;> cases hu : color u <;> cases hv : color v <;> simp [hu, hv]
    _ = (∑ u : V, ∑ v : V,
          if color u = s ∧ color v = !s then x u v ω else 0) -
        (∑ u : V, ∑ v : V,
          if color u = !s ∧ color v = s then x u v ω else 0) := by
      simp only [Finset.sum_sub_distrib]

omit [Fintype Ω] in
private theorem sum_endpoint_divergence
    (color : V → Bool) (a b : V) (ha : color a = true) (hb : color b = false)
    (x : V → V → Ω → ℝ) (ω : Ω) (sign : ℝ)
    (hdiv : ∀ u, divergence x u ω =
      if u = a then sign else if u = b then -sign else 0) :
    flow color true false x ω - flow color false true x ω = sign := by
  have hsum := sum_divergence color true x ω
  simp only [Bool.not_true] at hsum
  rw [← hsum]
  calc
    (∑ u : V, if color u = true then divergence x u ω else 0) =
        ∑ u : V, if u = a then sign else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hdiv]
      by_cases hua : u = a
      · subst u
        simp [ha]
      · by_cases hub : u = b
        · subst u
          simp [hua, hb]
        · simp [hua, hub]
    _ = sign := by simp

omit [Fintype Ω] [LinearOrder V] in
private theorem swap_cut_sum (color : V → Bool) (x : V → V → Ω → ℝ) (ω : Ω) :
    (∑ p ∈ SubtourSquares.cutEdges color, x p.2 p.1 ω) =
      ∑ p ∈ SubtourSquares.cutEdges color, x p.1 p.2 ω := by
  refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [SubtourSquares.cutEdges, mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.symm
  · intro p₁ _ p₂ _ hp
    simp only [Prod.mk.injEq] at hp
    exact Prod.ext hp.2 hp.1
  · intro p hp
    refine ⟨(p.2, p.1), ?_, by cases p; rfl⟩
    simp only [SubtourSquares.cutEdges, mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.symm
  · intro p _
    rfl

omit [Fintype Ω] [LinearOrder V] in
private theorem ordered_cut_eq_flow (color : V → Bool)
    (x : V → V → Ω → ℝ) (ω : Ω) :
    (∑ p ∈ SubtourSquares.cutEdges color, x p.1 p.2 ω) =
      flow color true false x ω + flow color false true x ω := by
  rw [SubtourSquares.cutEdges, sum_filter, Fintype.sum_prod_type_right, sum_comm]
  unfold flow
  calc
    (∑ u : V, ∑ v : V, if color u ≠ color v then x u v ω else 0) =
        ∑ u : V, ∑ v : V,
          ((if color u = true ∧ color v = false then x u v ω else 0) +
            if color u = false ∧ color v = true then x u v ω else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      cases hu : color u <;> cases hv : color v <;> simp [hu, hv]
    _ = (∑ u : V, ∑ v : V,
          if color u = true ∧ color v = false then x u v ω else 0) +
        ∑ u : V, ∑ v : V,
          if color u = false ∧ color v = true then x u v ω else 0 := by
      simp only [Finset.sum_add_distrib]

omit [Fintype Ω] in
/-- The canonical unordered cut sum equals the total directed cut flow. -/
theorem unorderedCut_eq_directedCut (color : V → Bool)
    (x : V → V → Ω → ℝ) :
    unorderedCut color x = directedCut color x := by
  funext ω
  have hdouble := StandardSOS.sum_cutEdges_double
    (f := color) (g := fun p : V × V => x p.1 p.2 ω + x p.2 p.1 ω)
    (fun u v => by ring)
  have hswap := swap_cut_sum color x ω
  unfold unorderedCut directedCut flow
  change (∑ e ∈ StandardSOS.cutEdges color,
    (fun p : V × V => x p.1 p.2 ω + x p.2 p.1 ω) (StandardSA.ordered e)) = _
  rw [← hdouble]
  simp_rw [mul_add]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hswap]
  rw [ordered_cut_eq_flow]
  simp only [flow, Pi.add_apply]
  ring

omit [Fintype Ω] in
/-- Opposite path splitters decompose a cut slack into nonnegative events. -/
theorem cut_decomposition (color : V → Bool) (a b : V)
    (ha : color a = true) (hb : color b = false)
    (x p : V → V → Ω → ℝ)
    (hdivP : ∀ ω u, divergence p u ω =
      if u = a then 1 else if u = b then -1 else 0)
    (hdivQ : ∀ ω u, divergence (fun u v => x u v - p u v) u ω =
      if u = a then -1 else if u = b then 1 else 0) :
    unorderedCut color x - 2 =
      (2 : ℝ) • (flow color false true p +
        flow color true false (fun u v => x u v - p u v)) := by
  rw [unorderedCut_eq_directedCut]
  funext ω
  have hp := sum_endpoint_divergence color a b ha hb p ω 1 (hdivP ω)
  have hdivQ' : ∀ u, divergence (fun u v => x u v - p u v) u ω =
      if u = a then (-1 : ℝ) else if u = b then -(-1 : ℝ) else 0 := by
    intro u
    simpa using hdivQ ω u
  have hq := sum_endpoint_divergence color a b ha hb
    (fun u v => x u v - p u v) ω (-1) hdivQ'
  unfold directedCut
  simp only [Pi.add_apply, Pi.sub_apply, Pi.ofNat_apply, Pi.smul_apply, smul_eq_mul]
  have hxOut : flow color true false x ω =
      flow color true false p ω +
        flow color true false (fun u v => x u v - p u v) ω := by
    unfold flow
    simp_rw [Pi.sub_apply]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    split_ifs <;> ring
  have hxIn : flow color false true x ω =
      flow color false true p ω +
        flow color false true (fun u v => x u v - p u v) ω := by
    unfold flow
    simp_rw [Pi.sub_apply]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    split_ifs <;> ring
  rw [hxOut, hxIn]
  ring_nf at hp hq ⊢
  linarith

omit [Fintype Ω] in
private theorem mul_idem_square {f g : Ω → ℝ} (hg : g * g = g) :
    f ^ 2 * g = (f * g) ^ 2 := by
  funext ω
  have hpoint := congr_fun hg ω
  simp only [Pi.mul_apply, Pi.pow_apply] at hpoint ⊢
  nlinarith

omit [Fintype Ω] in
/-- Two Boolean paths give the standard unordered subtour localizer. -/
theorem cut_slack_square_nonneg
    (degree : DegreeSystem Ω) (mu : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (d r : ℕ)
    (hpositive : ∀ z ∈ degree.space (d + r), 0 ≤ mu (z ^ 2))
    (color : V → Bool) (a b : V) (ha : color a = true) (hb : color b = false)
    (x p : V → V → Ω → ℝ)
    (hx : ∀ u v, x u v ∈ degree.space r)
    (hp : ∀ u v, p u v ∈ degree.space r)
    (hpBool : ∀ u v, p u v * p u v = p u v)
    (hqBool : ∀ u v, (x u v - p u v) * (x u v - p u v) = x u v - p u v)
    (hdivP : ∀ ω u, divergence p u ω =
      if u = a then 1 else if u = b then -1 else 0)
    (hdivQ : ∀ ω u, divergence (fun u v => x u v - p u v) u ω =
      if u = a then -1 else if u = b then 1 else 0)
    (h : Ω → ℝ) (hh : h ∈ degree.space d) :
    0 ≤ mu (h ^ 2 * (unorderedCut color x - 2)) := by
  rw [cut_decomposition color a b ha hb x p hdivP hdivQ]
  rw [show h ^ 2 * ((2 : ℝ) •
      (flow color false true p + flow color true false (fun u v => x u v - p u v))) =
        (2 : ℝ) • (h ^ 2 * flow color false true p) +
          (2 : ℝ) • (h ^ 2 * flow color true false (fun u v => x u v - p u v)) by
    ext ω
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring]
  rw [map_add]
  apply add_nonneg
  · rw [map_smul]
    change 0 ≤ 2 * mu (h ^ 2 * flow color false true p)
    apply mul_nonneg (by norm_num)
    have hflow : h ^ 2 * flow color false true p =
        ∑ u : V, ∑ v : V,
          if color u = false ∧ color v = true then (h * p u v) ^ 2 else 0 := by
      funext ω
      unfold flow
      simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : color u = false ∧ color v = true
      · simp only [huv, if_true, Pi.pow_apply, Pi.mul_apply]
        exact congr_fun (mul_idem_square (hpBool u v)) ω
      · simp [huv]
    rw [hflow, map_sum]
    apply sum_nonneg
    intro u _
    rw [map_sum]
    apply sum_nonneg
    intro v _
    by_cases huv : color u = false ∧ color v = true
    · simp only [if_pos huv]
      exact hpositive _ (degree.mul_mem hh (hp u v))
    · simp [huv]
  · rw [map_smul]
    change 0 ≤ 2 * mu (h ^ 2 * flow color true false (fun u v => x u v - p u v))
    apply mul_nonneg (by norm_num)
    have hflow : h ^ 2 * flow color true false (fun u v => x u v - p u v) =
        ∑ u : V, ∑ v : V,
          if color u = true ∧ color v = false then (h * (x u v - p u v)) ^ 2 else 0 := by
      funext ω
      unfold flow
      simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : color u = true ∧ color v = false
      · simp only [huv, if_true, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
        exact congr_fun (mul_idem_square (hqBool u v)) ω
      · simp [huv]
    rw [hflow, map_sum]
    apply sum_nonneg
    intro u _
    rw [map_sum]
    apply sum_nonneg
    intro v _
    by_cases huv : color u = true ∧ color v = false
    · simp only [if_pos huv]
      exact hpositive _ (degree.mul_mem hh ((degree.space r).sub_mem (hx u v) (hp u v)))
    · simp [huv]

#print axioms unorderedCut_eq_directedCut
#print axioms cut_decomposition
#print axioms cut_slack_square_nonneg

end

end PathSplitSquares
