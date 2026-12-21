import ThirdConnection
import EvenComponents

/-!
# Shore density bound

Each part can use a share of a total allowance of two. The edge weights pay for the other cuts.
-/

namespace RailBridge.Uniform
open Finset

private lemma border_fiber_sum {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (g : E → V × V) (x : E → ℝ) (t : V → V) (q : V) :
    (∑ e ∈ border g (univ.filter fun v => t v = q), x e) =
      ∑ e : E, if decide (t (g e).1 = q) ≠ decide (t (g e).2 = q) then x e else 0 := by
  rw [border, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  have h : (¬ ((g e).1 ∈ univ.filter (fun v => t v = q) ↔
      (g e).2 ∈ univ.filter (fun v => t v = q))) ↔
      (decide (t (g e).1 = q) ≠ decide (t (g e).2 = q)) := by
    simp [decide_eq_decide]
  simp [h]

/-- Between `p` parts of `W`, the total edge weight is at least `p - 1`. -/
theorem shore_density {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (g : E → V × V) (W : Finset V) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (a : V → ℝ) (ha : ∑ v ∈ W, a v ≤ 2)
    (hcut : ∀ U : Finset V, (W ∩ U).Nonempty → ¬ W ⊆ U →
      2 ≤ (∑ e ∈ border g U, x e) + ∑ v ∈ W.filter (· ∈ U), a v) (t : V → V) :
    ((W.image t).card : ℝ) ≤ 1 +
      ∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0 := by
  have hnonneg : 0 ≤ ∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0 :=
    sum_nonneg fun e _ => ite_nonneg (hx e) le_rfl
  by_cases hcard : 2 ≤ (W.image t).card
  · have hq : ∀ q ∈ W.image t,
        2 ≤ (∑ e : E, if decide (t (g e).1 = q) ≠ decide (t (g e).2 = q) then x e else 0) +
          ∑ v ∈ W.filter (fun v => t v = q), a v := by
      intro q hq
      obtain ⟨w, hwW, hwq⟩ := mem_image.mp hq
      obtain ⟨q', hq', hne⟩ := exists_mem_ne (by omega : 1 < (W.image t).card) q
      obtain ⟨w', hw'W, hw'q⟩ := mem_image.mp hq'
      let U : Finset V := univ.filter fun v => t v = q
      have hneU : (W ∩ U).Nonempty := ⟨w, mem_inter.mpr ⟨hwW, mem_filter.mpr ⟨mem_univ w, hwq⟩⟩⟩
      have hnsub : ¬ W ⊆ U := fun hsub =>
        hne (hw'q.symm.trans (mem_filter.mp (hsub hw'W)).2)
      rw [← border_fiber_sum g x t q]
      simpa only [U, mem_filter, mem_univ, true_and] using hcut U hneU hnsub
    have hsum :
        (2 : ℝ) * ((W.image t).card : ℝ) ≤
          2 * (∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0) + ∑ v ∈ W, a v := by
      rw [← sum_fiber_cuts_weighted g x t]
      calc
        (2 : ℝ) * ((W.image t).card : ℝ) = ∑ _q ∈ W.image t, (2 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ q ∈ W.image t,
              ((∑ e : E, if decide (t (g e).1 = q) ≠ decide (t (g e).2 = q) then x e else 0) +
                ∑ v ∈ W.filter (fun v => t v = q), a v) := sum_le_sum hq
        _ ≤ _ := by
          rw [sum_add_distrib, sum_fiberwise_of_maps_to (g := t) (t := W.image t)
            (fun v hv => mem_image_of_mem t hv)]
          apply add_le_add_right
          apply sum_le_sum_of_subset_of_nonneg (image_subset_image (subset_univ W))
          exact fun _ _ _ => sum_nonneg fun e _ => ite_nonneg (hx e) le_rfl
    linarith
  · have hle : ((W.image t).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (W.image t).card ≤ 1)
    linarith

#print axioms shore_density

end RailBridge.Uniform
