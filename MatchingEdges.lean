import AtomicParity
import FractionalCuts
import Mathlib.Data.ZMod.Basic

/-!
# Edge family of an atomic matching

Each atomic matching gives a finite edge family.
Each vertex is an end of one edge, and the edge sum equals half of the objective value.
-/

namespace OddMatching

open FractionalCuts Finset

/-- Each atomic matching gives a finite edge family that covers each vertex one time.
For each symmetric cost, the edge sum equals half of the objective value. -/
theorem atom_as_edges {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : Atom x) :
    ∃ (E : Type) (_ : Fintype E) (d : E → V × V),
      (∀ f : V → ZMod 2, (∑ e, (f (d e).1 + f (d e).2)) = ∑ v, f v) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        (∑ e, c (d e).1 (d e).2) = objective c x / 2 := by
  classical
  choose mate hmate huniq using hx.exists_mate
  have hne : ∀ v, mate v ≠ v := by
    intro v h
    have h2 := hmate v
    rw [h, hx.diag v] at h2
    norm_num at h2
  have hinv : ∀ v, mate (mate v) = v := fun v =>
    (huniq (mate v) v ((hx.symm (mate v) v).trans (hmate v))).symm
  have hx_eq : ∀ u v, x u v = if v = mate u then 2 else 0 := by
    intro u v
    by_cases h : v = mate u
    · subst h
      simp [hmate u]
    · simp only [h, ↓reduceIte]
      exact (hx.entries u v).resolve_right fun h2 => h (huniq u v h2)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let S : Finset V := univ.filter fun v => e v < e (mate v)
  have hpart : ∀ {M : Type} [AddCommMonoid M] (g : V → M),
      (∑ u : S, (g u.1 + g (mate u.1))) = ∑ v : V, g v := by
    intro M _ g
    rw [Finset.sum_coe_sort S (fun v => g v + g (mate v)), sum_add_distrib]
    have hcomp : ∑ v ∈ S, g (mate v) = ∑ v ∈ Sᶜ, g v := by
      refine sum_bij (fun v _ => mate v) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [S, mem_compl, mem_filter, mem_univ, true_and] at hv ⊢
        rw [hinv]
        exact not_lt.mpr hv.le
      · intro u _ v _ huv
        have := congrArg mate huv
        simpa [hinv] using this
      · intro w hw
        simp only [S, mem_compl, mem_filter, mem_univ, true_and] at hw
        refine ⟨mate w, ?_, hinv w⟩
        simp only [S, mem_filter, mem_univ, true_and]
        rw [hinv]
        exact lt_of_le_of_ne (not_lt.mp hw) (fun h => hne w (e.injective h))
      · intro v _
        rfl
    rw [hcomp, sum_add_sum_compl]
  refine ⟨S, inferInstance, fun u => (u.1, mate u.1), ?_, ?_⟩
  · intro f
    simpa using hpart f
  · intro c hc
    have htwice := hpart (fun v => c v (mate v))
    have hlhs : (∑ u : S, (c u.1 (mate u.1) + c (mate u.1) (mate (mate u.1)))) =
        2 * ∑ u : S, c u.1 (mate u.1) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [hinv, hc (mate u.1) u.1]
      ring
    have hobj : objective c x = ∑ v : V, c v (mate v) := by
      unfold objective
      have hinner : ∀ u : V, (∑ v : V, c u v * x u v) = 2 * c u (mate u) := by
        intro u
        simp_rw [hx_eq]
        simp [mul_comm]
      simp_rw [hinner, ← mul_sum]
      ring
    dsimp only
    linarith

#print axioms atom_as_edges

end OddMatching
