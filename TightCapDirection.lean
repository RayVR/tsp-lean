import CutObjectives
import RailVertices

/-!
# The change of cap weights on a tight cut

The two points in a strict convex decomposition satisfy each tight cut of the mixture with equality.
On each such cut, the sum of changes on the cap edges is zero if all other weights stay fixed.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts

theorem tight_cap_direction {P X : Type} [Fintype P] [DecidableEq P]
    [Fintype X] [DecidableEq X]
    (v : P → X) (hv : Function.Injective v) (C : Equiv.Perm P)
    (hC : ∀ p, C (C p) ≠ p)
    {x y z : X → X → ℝ}
    (hx : SubtourFeasible x) (hy : SubtourFeasible y) (hz : SubtourFeasible z)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hm : ∀ a b, s * y a b + t * z a b = x a b)
    (hsupp : ∀ a b, y a b ≠ x a b → ∃ p,
      (a = v p ∧ b = v (C p)) ∨ (a = v (C p) ∧ b = v p))
    (f : X → Bool) (hf : PathSubtour.Nonconstant f)
    (hc : objective (fun u v => if f u ≠ f v then 1 else 0) x = 2) :
    ∑ p ∈ univ.filter (fun p => f (v p) ≠ f (v (C p))),
      (y (v p) (v (C p)) - x (v p) (v (C p))) = 0 := by
  classical
  let A : Finset X := univ.filter fun u => f u = true
  let cut : X → X → ℝ := fun u v => if f u ≠ f v then 1 else 0
  have hAne : A.Nonempty := by
    obtain ⟨a, b, hab⟩ := hf
    cases ha : f a <;> cases hb : f b
    · exact (hab (ha.trans hb.symm)).elim
    · exact ⟨b, by simp [A, hb]⟩
    · exact ⟨a, by simp [A, ha]⟩
    · exact (hab (ha.trans hb.symm)).elim
  have hAproper : A ≠ univ := by
    obtain ⟨a, b, hab⟩ := hf
    intro hAu
    have ha : a ∈ A := by rw [hAu]; exact mem_univ a
    have hb : b ∈ A := by rw [hAu]; exact mem_univ b
    exact hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hcut_delta (u v : X) : cut u v = CutObjectives.delta A u v := by
    cases hu : f u <;> cases hv' : f v <;> simp [cut, CutObjectives.delta, A, hu, hv']
  have hcut_value {q : X → X → ℝ} (hq : SubtourFeasible q) :
      2 ≤ objective cut q := by
    rw [show objective cut q = objective (CutObjectives.delta A) q from
      congrArg (fun d => objective d q) (funext fun u => funext fun v => hcut_delta u v)]
    rw [CutObjectives.objective_delta hq.symm]
    exact hq.subtour A hAne hAproper
  have hobj_mix : s * objective cut y + t * objective cut z = objective cut x := by
    have hinside : (∑ a, ∑ b, cut a b * x a b) =
        s * (∑ a, ∑ b, cut a b * y a b) +
          t * (∑ a, ∑ b, cut a b * z a b) := by
      calc
        (∑ a, ∑ b, cut a b * x a b) =
            ∑ a, ∑ b, cut a b * (s * y a b + t * z a b) := by
              apply sum_congr rfl
              intro a _
              apply sum_congr rfl
              intro b _
              rw [hm]
        _ = ∑ a, ∑ b, (s * (cut a b * y a b) + t * (cut a b * z a b)) := by
              apply sum_congr rfl
              intro a _
              apply sum_congr rfl
              intro b _
              ring
        _ = _ := by simp only [sum_add_distrib, ← mul_sum]
    unfold objective
    rw [hinside]
    ring
  have hycut : objective cut y = 2 := by
    have hylo := hcut_value hy
    have hzlo := hcut_value hz
    change objective cut x = 2 at hc
    have hy0 : s * (objective cut y - 2) = 0 := by
      have h₁ : 0 ≤ s * (objective cut y - 2) :=
        mul_nonneg hs.le (sub_nonneg.mpr hylo)
      have h₂ : 0 ≤ t * (objective cut z - 2) :=
        mul_nonneg ht.le (sub_nonneg.mpr hzlo)
      nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left hs.ne')
  let S : Finset P := univ.filter fun p => f (v p) ≠ f (v (C p))
  let d : X → X → ℝ := fun a b => y a b - x a b
  let cap : X → X → ℝ := fun a b =>
    ∑ p ∈ S, edgeInd (v p) (v (C p)) a b
  have hCp (p : P) : C p ≠ p := by
    intro h
    exact hC p (by rw [h, h])
  have hedge_unique {p q : P}
      (he : edgeInd (v q) (v (C q)) (v p) (v (C p)) ≠ 0) : q = p := by
    by_cases h₁ : v p = v q ∧ v (C p) = v (C q)
    · exact (hv h₁.1).symm
    by_cases h₂ : v p = v (C q) ∧ v (C p) = v q
    · have hpq : p = C q := hv h₂.1
      have hcpq : C p = q := hv h₂.2
      exfalso
      apply hC q
      calc
        C (C q) = C p := congrArg C hpq.symm
        _ = q := hcpq
    · simp [edgeInd, h₁, h₂] at he
  have hcap_edge (p : P) :
      cap (v p) (v (C p)) = if p ∈ S then 1 else 0 := by
    by_cases hp : p ∈ S
    · rw [if_pos hp]
      dsimp only [cap]
      rw [sum_eq_single p]
      · have hvp : v p ≠ v (C p) := fun h => hCp p (hv h).symm
        simp [edgeInd, hvp, hvp.symm]
      · intro q hq hqp
        by_cases hz : edgeInd (v q) (v (C q)) (v p) (v (C p)) = 0
        · exact hz
        · exact (hqp (hedge_unique hz)).elim
      · simp [hp]
    · rw [if_neg hp]
      dsimp only [cap]
      apply sum_eq_zero
      intro q hq
      by_cases hz : edgeInd (v q) (v (C q)) (v p) (v (C p)) = 0
      · exact hz
      · have hqp := hedge_unique hz
        subst q
        exact (hp hq).elim
  have hcap_symm (a b : X) : cap a b = cap b a := by
    dsimp only [cap]
    apply sum_congr rfl
    intro p hp
    simp only [edgeInd, and_comm]
    ring
  have hd_symm (a b : X) : d a b = d b a := by
    dsimp only [d]
    rw [hy.symm, hx.symm]
  have hpoint (a b : X) : cap a b * d a b = cut a b * d a b := by
    by_cases hd0 : d a b = 0
    · simp [hd0]
    obtain ⟨p, hp | hp⟩ := hsupp a b (sub_ne_zero.mp hd0)
    · rcases hp with ⟨rfl, rfl⟩
      rw [hcap_edge]
      simp [S, cut]
    · rcases hp with ⟨rfl, rfl⟩
      rw [hcap_symm, hcap_edge]
      have heq : cut (v (C p)) (v p) = cut (v p) (v (C p)) := by
        simp only [cut, ne_comm]
      rw [heq]
      simp [S, cut]
  have hobj_cap : objective cap d = objective cut d := by
    unfold objective
    congr 1
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    exact hpoint a b
  have hsum : (∑ p ∈ S, d (v p) (v (C p))) = objective cap d := by
    rw [show objective cap d =
        ∑ p ∈ S, objective (edgeInd (v p) (v (C p))) d by
      exact CutObjectives.objective_sum d S fun p => edgeInd (v p) (v (C p))]
    apply sum_congr rfl
    intro p _
    exact (CutObjectives.objective_edge_value hd_symm (v p) (v (C p))).symm
  change (∑ p ∈ S, d (v p) (v (C p))) = 0
  rw [hsum, hobj_cap]
  have : objective cut d = objective cut y - objective cut x := by
    simp only [objective, d, mul_sub, sum_sub_distrib]
  rw [this, hycut]
  exact sub_eq_zero.mpr (by simpa [cut] using hc.symm)

#print axioms tight_cap_direction

end RailBridge.Subdivision
