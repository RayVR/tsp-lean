import CapWordOverlap

/-!
# Shared changes constrain both partitions

A change count of odd parity at a label gives a mark. All marks lie
on shared labels. With at most three shared labels, zero or two carry
a mark. Two marks have equal values in each selected partition.
-/

namespace RailBridge.CapWord
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V I J : Type} [DecidableEq V] [Fintype I] [Fintype J]
    {U : Word I V} {W : Word J V} {K : Finset V} {i : I} {j : J}
    {x : I → Bool} {y : J → Bool}

/-- The labels with odd change count in one word. -/
def marks (U : Word I V) (K : Finset V) (x : I → Bool) : Finset V :=
  K.filter fun v => boundary U x (fun w => if w = v then 1 else 0) ≠ 0

theorem marks_sub (U : Word I V) (K : Finset V) (x : I → Bool) :
    marks U K x ⊆ K := filter_subset _ _

theorem marks_unique {v : V} (x : I → Bool) (hv : v ∈ K) (hi : U.pos i = v)
    (hu : ∀ j, U.pos j = v → j = i) :
    v ∈ marks U K x ↔ Change U x i := by
  subst v
  simp [marks,hv,boundary_unique U x hu]

theorem marks_eq (K : Finset V) (h : ∀ p, boundary U x p = boundary W y p) :
    marks U K x = marks W K y := by simp only [marks,h]

variable [Fintype V]

private theorem eval_sum (U : Word I V) (x : I → Bool) (p : V → 𝔽) :
    ∑ v, p v * boundary U x (fun w => if w = v then 1 else 0) = boundary U x p := by
  unfold boundary
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  cases hx : x k <;>
    simp [mul_sub,sum_sub_distrib,mul_ite]

theorem sum_marks (hU : Side U K i) (hW : Side W K j)
    (hne : U.pos i ≠ W.pos j) (hb : ∀ p, boundary U x p = boundary W y p) (p : V → 𝔽) :
    ∑ v ∈ marks U K x, p v = boundary U x p := by
  let f (v : V) := boundary U x (fun w => if w = v then 1 else 0)
  have hm (v : V) (hv : f v ≠ 0) : v ∈ K := by
    have h₁ : ∃ a, U.pos a = v := by
      by_contra! hn
      exact hv (by simp [f,boundary_at,hn])
    have h₂ : ∃ a, W.pos a = v := by
      by_contra! hn
      exact hv (by unfold f; rw [hb]; simp [boundary_at,hn])
    obtain ⟨a,rfl⟩ := h₁
    obtain ⟨b,hba⟩ := h₂
    by_cases ha : U.pos a = U.pos i
    · rw [← hba]
      exact hW.inside _ (by rw [hba,ha]; exact hne)
    exact hU.inside _ ha
  rw [← eval_sum U x p]
  refine (sum_congr (s₂ := marks U K x) rfl ?_).trans
    (sum_subset (subset_univ _) ?_)
  · intro v hv
    have ht : f v ≠ 0 := (mem_filter.mp hv).2
    have hf : f v = 1 := (show ∀ z : 𝔽, z ≠ 0 → z = 1 by decide) _ ht
    exact (by change p v = p v * f v; rw [hf,mul_one])
  · intro v _ hv
    have hz : f v = 0 := by
      by_contra hn
      exact hv (mem_filter.mpr ⟨hm v hn,hn⟩)
    exact (by change p v * f v = 0; rw [hz,mul_zero])

omit [Fintype V] [DecidableEq V] in
theorem marks_card {M : Finset V} (hk : K.card ≤ 3) (hm : M ⊆ K)
    (he : ∑ _ ∈ M, (1 : 𝔽) = 0) : M.card = 0 ∨ M.card = 2 := by
  have hc := (card_le_card hm).trans hk
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  interval_cases h : M.card <;> simp_all
  exact (by decide : (3 : 𝔽) ≠ 0) he

omit [Fintype V] in
theorem two_marks {M : Finset V} (hm : M.card = 2) {g : V → V}
    (h : ∀ f : V → 𝔽, ∑ v ∈ M, f (g v) = 0) :
    ∀ a ∈ M, ∀ b ∈ M, g a = g b := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hm
  have he := h (fun v => if v = g a then 1 else 0)
  have hg : g b = g a := by
    by_contra hn
    rw [sum_insert (by simp [hab]), sum_singleton] at he
    simp [hn] at he
  simp [hg]

theorem marked_partition (hU : Side U K i) (hW : Side W K j)
    (hne : U.pos i ≠ W.pos j) (hb : ∀ p, boundary U x p = boundary W y p)
    {g : V → V} {b : Bool} (hg : ∀ a, x a = b → g (U.pos a) = g (U.pos (U.next a)))
    (f : V → 𝔽) : ∑ v ∈ marks U K x, f (g v) = 0 := by
  rw [sum_marks hU hW hne hb (fun v => f (g v))]
  exact boundary_eq_zero U x (b := b) (fun a ha => congrArg f (hg a ha))

end
end RailBridge.CapWord
