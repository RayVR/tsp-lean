import PartitionJoin
import ParityCharacter

/-!
# Connections on the support of the first budget

The two budgets use the same edge list.
Restrict the first list to its positive entries before the round to integral edges.
-/

namespace RailBridge.Uniform

open Finset

private lemma support_sum {E : Type} [Fintype E]
    (S : Finset E) (f : E → ℝ) (hf : ∀ e, e ∉ S → f e = 0) :
    (∑ e : ↥S, f e.1) = ∑ e, f e := by
  rw [sum_coe_sort]
  exact sum_subset (subset_univ S) fun e _ he => hf e he

theorem fractional_shore {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] (r : V) (g : E → V × V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (W K : Finset V) (hne : W.Nonempty)
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hd : ∀ e, x e ≠ 0 → (g e).1 ∈ W ∧ (g e).2 ∈ W)
    (hi : ∀ e, x e ≠ 0 → (g e).1 ∈ W \ K → (g e).2 ∉ W \ K)
    (hm : ∀ v ∈ W \ K, (∑ e ∈ border g {v}, x e) = 2)
    (hpart : ∀ t : V → V, ((W.image t).card : ℝ) ≤ 1 +
      ∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hq : ∀ v ∈ Wᶜ, (∑ e ∈ border g {v}, a e) = 4)
    (hz : ∀ e, (g e).1 ∈ Wᶜ → (g e).2 ∈ Wᶜ → a e = 0)
    (hcut : ∀ U : Finset V, (K ∩ U).Nonempty → ¬ K ⊆ U →
      2 ≤ ∑ e ∈ border g U, a e) :
    TourBudget g r (fun e => x e + a e / 2) := by
  classical
  let S := univ.filter fun e => x e ≠ 0
  have hS : ∀ e, e ∉ S → x e = 0 := fun e he => by simpa [S] using he
  intro c cs cz _ ct
  obtain ⟨l, ht, hle⟩ := partition_join W K hne (fun e : ↥S => g e.1) (fun e : ↥S => x e.1)
    (fun e => hx e.1)
    (fun e => hd e.1 (mem_filter.mp e.2).2)
    (fun e => hi e.1 (mem_filter.mp e.2).2)
    (fun v hv => by
      rw [← hm v hv]
      simp only [border, sum_filter]
      exact support_sum S (fun e => if ¬((g e).1 ∈ ({v} : Finset V) ↔ (g e).2 ∈ ({v} : Finset V))
        then x e else 0) fun e he => by simp [hS e he])
    (fun t => by
      rw [support_sum S (fun e => if t (g e).1 ≠ t (g e).2 then x e else 0) fun e he => by
        simp [hS e he]]
      exact hpart t)
    g hl a ha hq hz hcut r c cs cz ct
  refine ⟨l, ht, hle.trans_eq ?_⟩
  rw [support_sum S (fun e => x e * c (g e).1 (g e).2) fun e he => by simp [hS e he],
    sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

#print axioms fractional_shore

end RailBridge.Uniform
