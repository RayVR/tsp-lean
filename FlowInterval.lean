import CycleFlow

/-!
# One parameter for the directed fractional weights

The fractional edges give a Hamiltonian cycle. One light edge
gives the orientation weights on the complete cycle.
-/

namespace FundamentalMatch
open FractionalCuts Finset
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]
variable {M H L : W → W} {F : Equiv.Perm W} {a : ℝ} {A B : Matrix W W ℝ}

private theorem flow_support (hA : A ∈ doublyStochastic ℝ W)
    (hp : pairPoint M A = table M H L a) (v j : W)
    (hh : j ≠ H v) (hl : j ≠ L v) : A v j = 0 := by
  have he := congrFun (congrFun hp v) j
  simp only [pairPoint,table,if_neg hh,if_neg hl] at he
  linarith [hA.1 v j,hA.1 j v]

private theorem flow_row (hA : A ∈ doublyStochastic ℝ W)
    (hp : pairPoint M A = table M H L a) (hne : ∀ v, H v ≠ L v) (v : W) :
    A v (H v) + A v (L v) = 1 := by
  rw [← sum_pair (f := A v) (hne v), ← sum_row_of_mem_doublyStochastic hA v]
  apply sum_subset (subset_univ _)
  intro j _ hj
  simp at hj
  exact flow_support hA hp v j hj.1 hj.2

omit [Fintype W] in
private theorem flow_skew
    (ha : pairPoint M A = table M H L a) (hb : pairPoint M B = table M H L a)
    (i j : W) : A i j + A j i = B i j + B j i := by
  have h := congrFun (congrFun (ha.trans hb.symm) i) j
  unfold pairPoint at h
  linarith

private theorem flow_unique
    (hH : IsMatching H) (hL : IsMatching L) (hne : ∀ v, H v ≠ L v)
    (hF : F.IsCycleOn Set.univ)
    (he : ∀ v i, (if i = H v then (1:ℝ) else 0) + (if i = L v then 1 else 0) =
      (permEdge F v i : ℝ))
    (hA : A ∈ doublyStochastic ℝ W) (hB : B ∈ doublyStochastic ℝ W)
    (ha : pairPoint M A = table M H L a) (hb : pairPoint M B = table M H L a)
    (r : W) (hr : A r (L r) = B r (L r)) : A = B := by
  have one (i : W) : A i (L i) = B i (L i) ↔ A i (H i) = B i (H i) := by
    constructor <;> intro hi <;> linarith [flow_row hA ha hne i,flow_row hB hb hne i]
  have step (i : W) (hi : A i (L i) = B i (L i)) : A (F i) (L (F i)) = B (F i) (L (F i)) := by
    rcases fractional_successor he i with h|h
    · rw [h,(one (H i)),hH.1]
      linarith [(one i).mp hi,flow_skew ha hb i (H i)]
    rw [h,hL.1]
    linarith [flow_skew ha hb i (L i)]
  have walk (n : ℕ) : A ((F ^ n) r) (L ((F ^ n) r)) = B ((F ^ n) r) (L ((F ^ n) r)) := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact step _ ih
  have hsame (v : W) : A v (L v) = B v (L v) := by
    have hcycle : F.IsCycleOn (↑(univ : Finset W) : Set W) := by simpa using hF
    obtain ⟨n,_,hv⟩ := hcycle.exists_pow_eq (mem_univ r) (mem_univ v)
    exact hv ▸ walk n
  ext v i
  by_cases hh : i = H v
  · rw [hh]
    exact (one v).mp (hsame v)
  by_cases hl : i = L v
  · rw [hl]
    exact hsame v
  rw [flow_support hA ha v i hh hl,flow_support hB hb v i hh hl]

omit [Fintype W] in
theorem reverse_fractional
    (he : ∀ v i, (if i = H v then (1:ℝ) else 0) + (if i = L v then 1 else 0) =
      (permEdge F v i : ℝ)) (v i : W) :
    (if i = H v then (1:ℝ) else 0) + (if i = L v then 1 else 0) =
      (permEdge F.symm v i : ℝ) := by
  rw [he]
  simp only [permEdge, Equiv.symm_apply_eq]
  simp only [eq_comm (a := v) (b := F i), eq_comm (a := i) (b := F v),add_comm]

omit [Fintype W] in
theorem cycleFlow_light
    (hne : ∀ v, H v ≠ L v)
    (he : ∀ v i, (if i = H v then (1:ℝ) else 0) + (if i = L v then 1 else 0) =
      (permEdge F v i : ℝ)) (v : W) (a : ℝ) :
    (cycleFlow H F a v (L v) = 2*a ∧ cycleFlow H F.symm a v (L v) = 0) ∨
    (cycleFlow H F a v (L v) = 0 ∧ cycleFlow H F.symm a v (L v) = 2*a) := by
  have h := he v (L v)
  simp only [permEdge,if_neg (Ne.symm (hne v)),ite_true, zero_add,
    Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] at h
  by_cases hi : F v = L v <;> by_cases hj : F (L v) = v
  all_goals simp [cycleFlow,Equiv.toPEquiv_apply,Equiv.symm_apply_eq,hi,hj,Ne.symm (hne v),
    eq_comm (a := v) (b := F (L v)), eq_comm (a := L v) (b := F v)] at h ⊢

/-- For a fixed alternating cycle, the set of compatible matrices is one segment. -/
theorem cycleFlow_interval (M : W → W)
    (hH : IsMatching H) (hL : IsMatching L) (hne : ∀ v, H v ≠ L v)
    (hF : F.IsCycleOn Set.univ)
    (he : ∀ v i, (if i = H v then (1:ℝ) else 0) + (if i = L v then 1 else 0) =
      (permEdge F v i : ℝ))
    (ha : 0 < a) (hb : a ≤ 1/2) (r : W) (A : Matrix W W ℝ) :
    (A ∈ doublyStochastic ℝ W ∧ pairPoint M A = table M H L a) ↔
      ∃ s ∈ Set.Icc (0:ℝ) 1, A = s • cycleFlow H F a + (1-s) • cycleFlow H F.symm a := by
  let U := cycleFlow H F a
  let V := cycleFlow H F.symm a
  let C := fun s : ℝ => s • U + (1-s) • V
  have feasible (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      C s ∈ doublyStochastic ℝ W ∧ pairPoint M (C s) = table M H L a := by
    constructor
    · exact convex_doublyStochastic (cycleFlow_stochastic hH F ha.le hb)
        (cycleFlow_stochastic hH F.symm ha.le hb) hs.1 (sub_nonneg.mpr hs.2) (by ring)
    funext i j
    have hu := congrFun (congrFun (cycleFlow_point M hH he a) i) j
    have hv := congrFun (congrFun (cycleFlow_point M hH (reverse_fractional he) a) i) j
    simp only [pairPoint, C, U, V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hu hv ⊢
    linear_combination s * hu + (1-s) * hv
  constructor
  · rintro ⟨hA,hp⟩
    have ht : A r (L r) + A (L r) r = 2*a := by
      have e := congrFun (congrFun hp r) (L r)
      simp only [pairPoint,table,if_neg (hne r).symm,ite_true] at e
      linarith
    let t := A r (L r) / (2*a)
    have ht0 : 0 ≤ t := div_nonneg (hA.1 r _) (by positivity)
    have ht1 : t ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*a)).mpr
      linarith [hA.1 (L r) r]
    have hte : t * (2*a) = A r (L r) := div_mul_cancel₀ _ (by positivity)
    obtain ⟨s,hs,hr⟩ : ∃ s ∈ Set.Icc (0:ℝ) 1, A r (L r) = (C s) r (L r) := by
      rcases cycleFlow_light hne he r a with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact ⟨t,⟨ht0,ht1⟩,by simp [C,U,V,h₁,h₂,hte]⟩
      · refine ⟨1-t,⟨by linarith,by linarith⟩,?_⟩
        simp [C,U,V,h₁,h₂,hte]
    exact ⟨s,hs,flow_unique hH hL hne hF he hA (feasible s hs).1 hp (feasible s hs).2 r hr⟩
  · rintro ⟨s,hs,rfl⟩
    exact feasible s hs

#print axioms cycleFlow_interval

end
end FundamentalMatch
