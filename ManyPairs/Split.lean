import Prescribed.SmallCuts
import CycleMidpoint.Blocks

/-!
# Split vertices for many marked pairs

Each marked pair gets one detached vertex and one connector.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

def marksAt (v : J → V) (M : J → Finset E) (e : E) (u : V) : Finset J :=
  univ.filter fun j => v j = u ∧ e ∈ M j

def manySplitVertex (v : J → V) (M : J → Finset E) (e : E) (u : V) : V ⊕ J :=
  if h : (marksAt v M e u).Nonempty then Sum.inr h.choose else Sum.inl u

def manySplit (g : E → V × V) (v : J → V) (M : J → Finset E) :
    E ⊕ J → (V ⊕ J) × (V ⊕ J)
  | .inl e => (manySplitVertex v M e (g e).1, manySplitVertex v M e (g e).2)
  | .inr j => (.inl (v j), .inr j)

def manyCollapse (v : J → V) : V ⊕ J → V
  | .inl u => u
  | .inr j => v j

omit [Fintype V] [Fintype E] [DecidableEq J] in
theorem marksAt_unique (v : J → V) (M : J → Finset E)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    {e : E} {u : V} {i j : J} (hi : i ∈ marksAt v M e u)
    (hj : j ∈ marksAt v M e u) : i = j := by
  by_contra hn
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  exact disjoint_left.mp (hd i j hn (hi'.1.trans hj'.1.symm)) hi'.2 hj'.2

omit [Fintype V] [Fintype E] [DecidableEq J] in
theorem manySplitVertex_eq_inr_iff (v : J → V) (M : J → Finset E)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (e : E) (u : V) (j : J) :
    manySplitVertex v M e u = Sum.inr j ↔ v j = u ∧ e ∈ M j := by
  have hj : j ∈ marksAt v M e u ↔ v j = u ∧ e ∈ M j := by simp [marksAt]
  rw [← hj]
  unfold manySplitVertex
  split
  · next h =>
    constructor
    · intro he
      have hc : h.choose = j := Sum.inr.inj he
      exact hc ▸ h.choose_spec
    · intro hj
      exact congrArg Sum.inr (marksAt_unique v M hd h.choose_spec hj)
  · next h =>
    simp only [Sum.inl.injEq, Sum.inl_ne_inr, false_iff]
    exact fun hj => h ⟨j, hj⟩

omit [Fintype V] [Fintype E] [DecidableEq J] in
theorem manyCollapse_splitVertex (v : J → V) (M : J → Finset E)
    (e : E) (u : V) : manyCollapse v (manySplitVertex v M e u) = u := by
  unfold manySplitVertex
  split
  · next h => exact (mem_filter.mp h.choose_spec).2.1
  · rfl

omit [Fintype V] [Fintype E] [DecidableEq J] in
theorem manySplit_loopless (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : J → V) (M : J → Finset E) :
    ∀ e, (manySplit g v M e).1 ≠ (manySplit g v M e).2 := by
  rintro (e | j) he
  · exact hl e (by
      simpa only [manySplit, manyCollapse_splitVertex] using congrArg (manyCollapse v) he)
  · simp [manySplit] at he

omit [Fintype V] in
theorem manySplit_project_edges (D : Finset (E ⊕ J)) (v : J → V)
    (M : J → Finset E) (h : EvenState (manySplit g v M) D) :
    EvenState g (univ.filter fun e => Sum.inl e ∈ D) := by
  intro f
  specialize h (f ∘ manyCollapse v)
  rw [show D = univ.filter fun i => i ∈ D by simp, sum_filter, Fintype.sum_sum_type] at h
  simp only [Function.comp_apply, manySplit] at h
  simp_rw [manyCollapse_splitVertex] at h
  simpa only [manyCollapse,
    show ∀ x : ZMod 2, x + x = 0 by decide, ite_self, sum_const_zero, add_zero,
    sum_filter] using h

omit [Fintype V] in
theorem manySplit_physical_indicator (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j))
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (j : J) (e : E) :
    (if (manySplit g v M (.inl e)).1 = Sum.inr j then (1 : ZMod 2) else 0) +
      (if (manySplit g v M (.inl e)).2 = Sum.inr j then 1 else 0) =
        if e ∈ M j then 1 else 0 := by
  simp only [manySplit, manySplitVertex_eq_inr_iff v M hd]
  by_cases he : e ∈ M j
  · have hs := (hm j) he
    rw [CycleMidpoint.star_iff hl] at hs
    rcases hs with hs | hs
    · have hn : v j ≠ (g e).2 := fun h => hl e (hs.trans h)
      simp [he, hs, hn]
    · have hn : v j ≠ (g e).1 := fun h => hl e (h.symm.trans hs.symm)
      simp [he, hs, hn]
  · simp [he]

omit [Fintype V] in
theorem manySplit_project_pair (D : Finset (E ⊕ J))
    (hl : ∀ e, (g e).1 ≠ (g e).2) (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j))
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (h : EvenState (manySplit g v M) D) (j : J) :
    Sum.inr j ∈ D ↔ Odd ((univ.filter fun e => Sum.inl e ∈ D) ∩ M j).card := by
  let f (u : V ⊕ J) : ZMod 2 := if u = Sum.inr j then 1 else 0
  let X : Finset E := univ.filter fun e => Sum.inl e ∈ D
  have hs : (((X ∩ M j).card : ℕ) : ZMod 2) + (if Sum.inr j ∈ D then 1 else 0) = 0 := by
    specialize h f
    rw [show D = univ.filter fun i => i ∈ D by simp, sum_filter, Fintype.sum_sum_type] at h
    have h₁ : (∑ e : E, if Sum.inl e ∈ D then (if e ∈ M j then (1 : ZMod 2) else 0)
        else 0) = ((X ∩ M j).card : ZMod 2) := by
      rw [← sum_filter, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [show ∀ e : E, f (manySplit g v M (.inl e)).1 +
        f (manySplit g v M (.inl e)).2 = if e ∈ M j then 1 else 0 by
      intro e; exact manySplit_physical_indicator hl v M hm hd j e] at h
    rw [h₁] at h
    have hk (k : J) :
        (if Sum.inr k ∈ D then f (manySplit g v M (.inr k)).1 +
          f (manySplit g v M (.inr k)).2 else 0) =
        if k = j then if Sum.inr j ∈ D then 1 else 0 else 0 := by
      by_cases hkj : k = j <;> simp [hkj, f, manySplit]
    simpa only [hk, sum_ite_eq', mem_univ, if_true] using h
  change Sum.inr j ∈ D ↔ Odd (X ∩ M j).card
  rw [← Nat.not_even_iff_odd, ← ZMod.eq_zero_iff_even]
  by_cases hj : Sum.inr j ∈ D
  · simp only [if_pos hj] at hs
    exact iff_of_true hj (fun hzero => by simp [hzero] at hs)
  · simp only [if_neg hj, add_zero] at hs
    exact iff_of_false hj (fun heven => heven hs)

end
end RailBridge.Paired
