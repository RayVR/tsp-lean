import AvoidedRank
import ColorTour

/-!
# Connect a fixed pair of complementary colors

For cuts without one color, a minimum size of `k` gives a budget of `2/k` for each edge.
Vertex charges can cover deficits.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {g : E → V × V} {T : Bool → Finset E}

/-- The same set of connectors works for the two colors in each sample. -/
theorem avoided_connectors (hall : Connected g univ) (hu : ∀ e, ∃! d, e ∈ T d)
    {k : ℕ} (hk : 0 < k) (a : Bool → V → ℕ) (ha : ∀ d, ∑ v, a d v ≤ k)
    (hcut : ∀ d (f : V → Bool), PathSubtour.Nonconstant f →
      (∀ e ∈ T d, f (g e).1 = f (g e).2) →
      k ≤ boundary g f + ∑ v ∈ univ.filter (fun v => f v = true), a d v) :
    ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (H : J → Finset E),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∀ j d, Connected g (T d ∪ H j)) ∧ ∀ e, Use p H e ≤ 2 / (k : ℝ) := by
  have hpart := partition_of_avoided_cuts (g := g) hk hu a ha (by
    intro d f hf ht
    simpa [boundary, jump, card_filter, ite_not] using hcut d f hf ht)
  rw [Fintype.card_bool] at hpart
  obtain ⟨J, _, p, F, hp, hp1, hc, hb⟩ :=
    (joint_rank_iff (fun _ => hall) (fun _ => zero_le_one)).mp hpart
  let H := fun j => F j ((),false) ∪ F j ((),true)
  refine ⟨J, inferInstance, p, H, hp, hp1, ?_, ?_⟩
  · intro j d
    refine connected_mono (hc j ((),d)) (union_subset_union (Subset.refl _) ?_)
    cases d
    · exact subset_union_left
    · exact subset_union_right
  intro e
  refine le_trans ?_ ((hb e).trans_eq (by push_cast; ring))
  unfold Use
  refine sum_le_sum fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
  have := hp j
  by_cases h : e ∈ F j ((),false) <;> by_cases h' : e ∈ F j ((),true) <;>
    simp [H, h, h']
  linarith

/-- The width condition applies only to cuts without one color. There is no degree condition. -/
theorem twelve_connectors (hu : ∀ e, ∃! d, e ∈ T d)
    (hcut : ∀ d (f : V → Bool), PathSubtour.Nonconstant f →
      (∀ e ∈ T d, f (g e).1 = f (g e).2) → 12 ≤ boundary g f) :
    ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (H : J → Finset E),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∀ j d, Connected g (T d ∪ H j)) ∧ ∀ e, Use p H e ≤ 1 / 6 := by
  have hall : Connected g univ := by
    intro f hf u v
    by_contra h
    have hb := hcut false f ⟨u,v,h⟩ (fun e _ => hf e (mem_univ _))
    simp [boundary, jump, fun e => hf e (mem_univ _)] at hb
  have h := avoided_connectors hall hu (k := 12) (by decide) (fun _ _ => 0) (by simp)
    (fun d f hf he => by simpa using hcut d f hf he)
  norm_num at h ⊢
  exact h

#print axioms avoided_connectors
#print axioms twelve_connectors

end RailBridge
