import DirectedLeakage
import DirectedWalk
import LayerObjective

/-!
For a fixed set of base cities, a positive distribution of permutations has a limit.
The cut localizers bound the mass of disconnected projections.
The proof uses a distribution of permutations.
-/

namespace DirectedGap
open Finset TSPRealTours

variable {Ω V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  [Nontrivial V]

/-- An explicit error bound for a probability distribution of directed cycle covers. -/
theorem cover_price_lower (p : W → V) (hp : Function.Surjective p)
    (c : V → V → ℝ) (hdiag : ∀ u, c u u = 0) (hc : ∀ u v, 0 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (C : ℝ) (hC : 0 ≤ C) (hopt : ∀ a l, IsTour a l → C ≤ pathCost c a l a)
    (R : Ω → W → W) (hr : ∀ s, Function.Bijective (R s))
    (μ : (Ω → ℝ) →ₗ[ℝ] ℝ) (hnorm : μ 1 = 1)
    (hpos : ∀ f, (∀ s, 0 ≤ f s) → 0 ≤ μ f)
    (d : ℕ) (h : DirectedSOS (d+1) (arcMoment R μ (2*(d+1)))) :
    (2*(d:ℝ)+1)^2 * C ≤
      (2*(d:ℝ)+1)^2 * μ (fun s => ∑ u, c (p u) (p (R s u))) +
        C * (2:ℝ)^(Fintype.card V) * (Fintype.card W + 1) := by
  classical
  let T := (2*(d:ℝ)+1)^2
  let P := fun s => ∑ u, c (p u) (p (R s u))
  let bad := fun (f : V → Bool) (s : Ω) =>
    if (∃ a b, f a ≠ f b) ∧ outMass (f ∘ p) (hit (R s)) = 0 then (1:ℝ) else 0
  have hbad (f : V → Bool) : T * μ (bad f) ≤ Fintype.card W + 1 := by
    by_cases hn : ∃ a b, f a ≠ f b
    · have hf : ∃ a b, (f ∘ p) a ≠ (f ∘ p) b := by
        obtain ⟨a,b,hab⟩ := hn
        obtain ⟨u,rfl⟩ := hp a
        obtain ⟨v,rfl⟩ := hp b
        exact ⟨u,v,hab⟩
      simpa [bad,hn,T] using directed_leakage R μ hnorm hpos d h (f ∘ p) hf
    · have hzero : bad f = 0 := by ext; simp [bad,hn]
      rw [hzero,map_zero,mul_zero]
      positivity
  have hs : T * (∑ f, μ (bad f)) ≤ (2:ℝ)^Fintype.card V * (Fintype.card W + 1) := by
    rw [mul_sum]
    simpa [Fintype.card_fun,mul_add] using
      (sum_le_sum (s := univ) fun f _ => hbad f)
  have point (s : Ω) : C ≤ P s + C * ∑ f, bad f s := by
    have hb (f : V → Bool) : 0 ≤ bad f s := by unfold bad; split <;> norm_num
    by_cases hconn : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
        ∃ u, f (p u) ≠ f (p (R s u))
    · obtain ⟨a,l,ht,hle⟩ := bijection_tour c hdiag hc htri p hp (R s) (hr s) hconn
      exact ((hopt a l ht).trans hle).trans
        (le_add_of_nonneg_right (mul_nonneg hC (sum_nonneg (fun f _ => hb f))))
    push_neg at hconn
    obtain ⟨f,hf,he⟩ := hconn
    have hout : outMass (f ∘ p) (hit (R s)) = 0 := by
      rw [outMass_hit]
      exact sum_eq_zero fun u _ => by simp [Function.comp,he u]
    have hone : (1:ℝ) ≤ ∑ j, bad j s := by
      calc
        _ = bad f s := by simp [bad,hf,hout]
        _ ≤ _ := single_le_sum (s := univ) (f := fun j => bad j s)
          (fun j _ => hb j) (mem_univ f)
    have hprice : 0 ≤ P s := sum_nonneg fun _ _ => hc _ _
    exact (le_mul_of_one_le_right hC hone).trans (le_add_of_nonneg_left hprice)
  have hm : C ≤ μ P + C * ∑ f, μ (bad f) := by
    have horder := hpos ((P + C • (∑ f, bad f)) - C • (1 : Ω → ℝ)) (fun s => by
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_apply,Pi.one_apply,mul_one]
      exact sub_nonneg.mpr (point s))
    rw [map_sub,map_add,μ.map_smul,μ.map_smul,map_sum,hnorm,
      smul_eq_mul,smul_eq_mul,mul_one] at horder
    exact sub_nonneg.mp horder
  change T * C ≤ T * μ P + _
  have ht : 0 ≤ T := sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left hm ht, mul_le_mul_of_nonneg_left hs hC]

#print axioms cover_price_lower

end DirectedGap
