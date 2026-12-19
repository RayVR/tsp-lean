import CycleMatching
import CycleBoundary
import CycleRepair

/-!
# A metric tour bound for expansions by cycles of equal length

Double a cheap perfect matching of the quotient for odd cycle length.
For even length, keep all unit paths single.
Two complementary sets of sides suffice for the bound.
-/

namespace CyclePorts

open Finset RailBridge RailMixture TSPRealTours

variable {V E : Type} {k : ℕ} [NeZero k]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (p : (E × Bool) ≃ (V × Fin k))
    (C : Equiv.Perm (E × Bool))
    (hC : ∀ j, p (C j) = ((p j).1,(p j).2 + 1))

include hC

variable {W : Type} [Fintype W] [DecidableEq W] [Nontrivial W]

/-- The unit path coefficient is 1 for even length and 1 + 1/k for odd length. -/
theorem cycle_metric (hk : 4 ≤ k)
    (hi : ∀ v, Function.Injective (neighbor p v))
    (hn : ∀ v, v ∉ neighbors p v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ neighbors p v).card ≤ 1)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (neighbors p v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (hcut : Odd k → ∀ f : V → Bool, PathSubtour.Nonconstant f →
      k ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f)
    (r : W) (L : E → List W) (hcover : ∀ v, ∃ e, v ∈ L e)
    (hL : ∀ e, 2 ≤ (L e).length)
    (c : W → W → ℝ) (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (1 + ((k % 2 : ℕ) : ℝ) / k) * (∑ e, line c (L e)) +
      (2/3 - 1 / (6 * (Fintype.card E : ℝ))) * portSum r L C c := by
  letI : Nonempty E := ⟨(hcover r).choose⟩
  obtain ⟨M,hm,hw⟩ := cheap_cycle_matching p (rail_distinct p hn) hcut (fun e => line c (L e))
  obtain ⟨S,hS⟩ := cycle_pair p C hC hk hi hn hg hsep M hm
  obtain ⟨l,hl,h⟩ := repair_cycles r L hcover hL C M S
    (fun P hP => (hS P hP).1) (fun P hP => (hS P hP).2) c cs cz ct
  refine ⟨l,hl,h.trans ?_⟩
  have hk' : (0 : ℝ) < k := by positivity
  have hcost : (∑ e ∈ M, line c (L e)) ≤ ((k % 2 : ℕ) : ℝ) / k * ∑ e, line c (L e) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hk',mul_comm]
    exact hw
  have he : 1/2 + (2 - 2 / (Fintype.card E : ℝ)) / 12 =
      2/3 - 1 / (6 * (Fintype.card E : ℝ)) := by
    rw [div_eq_mul_inv 1 (6 * _),mul_inv]
    ring
  rw [he,add_mul,one_mul]
  exact add_le_add (add_le_add le_rfl hcost) le_rfl

theorem cycle_four_thirds (hk : 4 ≤ k)
    (hi : ∀ v, Function.Injective (neighbor p v))
    (hn : ∀ v, v ∉ neighbors p v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ neighbors p v).card ≤ 1)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (neighbors p v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (hcut : Odd k → ∀ f : V → Bool, PathSubtour.Nonconstant f →
      k ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f)
    (r : W) (L : E → List W) (hcover : ∀ v, ∃ e, v ∈ L e)
    (hL : ∀ e, 2 ≤ (L e).length)
    (c : W → W → ℝ) (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      4/3 * ((∑ e, line c (L e)) + portSum r L C c / 2) := by
  obtain ⟨l,hl,h⟩ := cycle_metric p C hC hk hi hn hg hsep hcut r L hcover hL c cs cz ct
  refine ⟨l,hl,h.trans ?_⟩
  have hd (u v : W) : 0 ≤ c u v := by
    have huh := ct u v u
    rw [cz u,cs v u] at huh
    linarith
  have ha : 0 ≤ ∑ e, line c (L e) := sum_nonneg fun e _ => line_nonneg c hd _
  have hb : 0 ≤ portSum r L C c := sum_nonneg fun _ _ => hd _ _
  have hm : ((k % 2 : ℕ) : ℝ) / k ≤ 1/3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have he : k % 2 * 3 ≤ k := by omega
    rw [one_mul]
    exact_mod_cast he
  have h0 : 0 ≤ 1 / (6 * (Fintype.card E : ℝ)) := by positivity
  linarith only [mul_le_mul_of_nonneg_right hm ha,mul_nonneg h0 hb]

#print axioms cycle_metric
#print axioms cycle_four_thirds

end CyclePorts
