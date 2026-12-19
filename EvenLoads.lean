import ParallelLoads
import LineCore

/-!
# Even edge loads and connected support

For a multigraph, even degrees and connectivity are equivalent to a positive
even load on each proper cut.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Count the two ends of each edge with its multiplicity. -/
def loadDegree (g : E → V × V) (a : E → ℕ) (v : V) : ℕ :=
  ∑ e, ((if (g e).1 = v then a e else 0) + if (g e).2 = v then a e else 0)

private theorem load_cut_even (g : E → V × V) (a : E → ℕ)
    (he : ∀ v, Even (loadDegree g a v)) (z : V → Bool) :
    Even (∑ e, if z (g e).1 ≠ z (g e).2 then a e else 0) := by
  apply even_iff_two_dvd.mpr
  apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp
  let u : V → ZMod 2 := fun v => if z v then 1 else 0
  have h (e : E) :
      ((if z (g e).1 ≠ z (g e).2 then a e else 0 : ℕ) : ZMod 2) =
      (a e : ZMod 2) * (u (g e).1 + u (g e).2) := by
    have hzero : (1 + 1 : ZMod 2) = 0 := by decide
    cases h₁ : z (g e).1 <;> cases h₂ : z (g e).2 <;> simp [u,h₁,h₂,hzero]
  have hd (v : V) : (loadDegree g a v : ZMod 2) = 0 :=
    (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_iff_two_dvd.mp (he v))
  rw [Nat.cast_sum]
  simp_rw [h]
  calc
    _ = ∑ v, (loadDegree g a v : ZMod 2) * u v := by
      simp only [loadDegree, Nat.cast_sum, Nat.cast_add, sum_mul]
      rw [sum_comm (f := fun v e =>
        (((if (g e).1 = v then a e else 0 : ℕ) : ZMod 2) +
         ((if (g e).2 = v then a e else 0 : ℕ) : ZMod 2)) * u v)]
      apply sum_congr rfl
      intro e _
      simp [add_mul, sum_add_distrib, ite_mul, mul_add]
    _ = 0 := by simp [hd]

theorem even_load_iff (g : E → V × V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (a : E → ℕ) :
    (∀ z, PathSubtour.Nonconstant z →
      let n := ∑ e, if z (g e).1 ≠ z (g e).2 then a e else 0
      2 ≤ n ∧ Even n) ↔
    (∀ v, Even (loadDegree g a v)) ∧ Connected g (univ.filter fun e => 0 < a e) := by
  constructor
  · intro h
    constructor
    · intro v
      let z : V → Bool := fun u => decide (u = v)
      have heq : loadDegree g a v = ∑ e, if z (g e).1 ≠ z (g e).2 then a e else 0 := by
        apply sum_congr rfl
        intro e _
        by_cases h₁ : (g e).1 = v
        · have h₂ : (g e).2 ≠ v := fun h => hg e (h₁.trans h.symm)
          simp [z,h₁,h₂]
        by_cases h₂ : (g e).2 = v <;> simp [z,h₁,h₂]
      rw [heq]
      by_cases hn : PathSubtour.Nonconstant z
      · exact (h z hn).2
      have hz (e : E) : z (g e).1 = z (g e).2 := by
        by_contra hh
        exact hn ⟨_,_,hh⟩
      simp [hz]
    intro z hz u v
    by_contra hne
    have hcut := (h z ⟨u,v,hne⟩).1
    have he (e : E) : (if z (g e).1 ≠ z (g e).2 then a e else 0) = 0 := by
      by_cases hp : 0 < a e
      · simp [hz e (mem_filter.mpr ⟨mem_univ e,hp⟩)]
      simp [Nat.eq_zero_of_not_pos hp]
    simp [he] at hcut
  rintro ⟨he,hc⟩ z ⟨u,v,hne⟩
  have hpar := load_cut_even g a he z
  refine ⟨?_,hpar⟩
  by_contra hlt
  obtain ⟨m,hm⟩ := hpar
  apply hne
  apply hc z _ u v
  intro e hp
  by_contra h
  have hh := single_le_sum (s := univ)
    (f := fun e => if z (g e).1 ≠ z (g e).2 then a e else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ e)
  dsimp only at hh
  rw [if_pos (show z (g e).1 ≠ z (g e).2 from h)] at hh
  have := (mem_filter.mp hp).2
  omega

/-- An exact test for edge copies with possible parallel edges. -/
theorem half_edge_loads {k : ℕ} {x : V → V → ℝ} (hx : SubtourFeasible x)
    (g : E → V × V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hv : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      objective c x = (∑ e, c (g e).1 (g e).2) / 2) :
    WalkBudget x k ↔
    ∃ a : Fin (3 * k) → E → ℕ, (∀ e, ∑ j, a j e ≤ 2 * k) ∧
      ∀ j, (∀ v, Even (loadDegree g (a j) v)) ∧
        Connected g (univ.filter fun e => 0 < a j e) := by
  rw [walk_budget_iff_edge_loads hx g hg (fun _ => 2 * k) (by
    intro c hc
    rw [hv c hc, ← mul_sum]
    push_cast
    ring)]
  simp_rw [← even_load_iff g hg]

#print axioms half_edge_loads

end RailBridge.Subdivision
