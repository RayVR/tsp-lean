import PairRowPrices

/-!
# A two-bit flow with connected support suffices

Only the pairs in a connected set need a nonzero value.
All internal edges can have zero price. For positive prices the budget
can charge a smaller fixed set within each group.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Equiv.Perm (I × Bool)} {u v : J → I × Bool} {site : I → B}
open Chords
variable {U : I → I × Bool → 𝔽} {F : Finset (I × Bool)} {w : I × Bool → ℝ}
variable [Fintype B] [DecidableEq B]

/-- Only pairs of T enter the estimate. The lift still prescribes all pair sums. -/
theorem Doubled.spanning_price (h : Doubled R u v site) (hl : LocalCircuit R u v site)
    (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p)
    {s t : J → 𝔽} (hs : Conserved R u site s) (ht : Conserved R u site t)
    (T : Finset J) (ha : ∀ j ∈ T, s j = 1 ∨ t j = 1)
    (hc : Connects R (fun j : ↥T => u j.val) (fun j : ↥T => v j.val) F)
    (hb : 6 * (∑ p ∈ F, w p) + 2 * (∑ j ∈ T, min (w (u j)) (w (v j))) ≤ ∑ p, w p) :
    ∃ D : Fin 3 → Finset I, (∀ i, (univ.filter fun k => i ∈ D k).card = 2) ∧
      (∑ k, cheaper R U w (D k)) ≤ 2 * ∑ p, w p := by
  obtain ⟨x,y,hx,hy,hxs,hyt,he⟩ := h.lift_both hl hs ht
  obtain ⟨z,hz⟩ := three_of_sets (u := fun j : ↥T => u j.val) (v := fun j => v j.val)
    hx hy he (fun j => by rw [hxs j.val,hyt j.val]; exact ha _ j.property)
  refine hz.price hr hU hw hc ?_
  rw [← sum_attach T (fun j => min (w (u j)) (w (v j)))] at hb
  exact hb

omit [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] [Fintype J] in
theorem connects_of_groups (hi : ∀ f : I → 𝔽, (∀ p ∈ F, f p.1 = f (R p).1) →
      ∃ g : B → 𝔽, ∀ i, f i = g (site i))
    (hp : ∀ j (g : B → 𝔽), g (site (u j).1) + g (site (R (u j)).1) =
      g (site (v j).1) + g (site (R (v j)).1))
    (T : Finset J) (hc : ∀ g : B → 𝔽,
      (∀ j ∈ T, g (site (u j).1) = g (site (R (u j)).1)) →
      ∀ i l, g (site i) = g (site l)) :
    Connects R (fun j : ↥T => u j.val) (fun j : ↥T => v j.val) F := by
  intro X hA hT f hf i l
  let b (z : Bool) : 𝔽 := if z then 1 else 0
  obtain ⟨g,hg⟩ := hi (fun k => b (f k)) (fun p h => congrArg b (hf p (hA h)))
  have same (p) (h : p ∈ X) : g (site p.1) = g (site (R p).1) := by
    rw [← hg,← hg]
    exact congrArg b (hf p h)
  have eq (j) (hj : j ∈ T) :
      g (site (u j).1) = g (site (R (u j)).1) := by
    rcases hT ⟨j,hj⟩ with hu|hv
    · exact same _ hu
    exact (bit_eq _ _).mp ((hp j g).trans ((bit_eq _ _).mpr (same _ hv)))
  have inj : Function.Injective b := by
    intro a c
    cases a <;> cases c <;> simp [b]
  exact inj ((hg i).trans ((hc g eq i l).trans (hg l).symm))

omit [Fintype B] [DecidableEq I] in
private theorem Doubled.free_budget (h : Doubled R u v site) (hw : ∀ p, 0 ≤ w p)
    (hz : ∀ p, site p.1 = site (R p).1 → w p = 0)
    (T : Finset J) (hc : ∀ g : B → 𝔽,
      (∀ j ∈ T, g (site (u j).1) = g (site (R (u j)).1)) →
      ∀ i l, g (site i) = g (site l)) :
    ∃ A, Connects R (fun j : ↥T => u j.val) (fun j : ↥T => v j.val) A ∧
      6 * (∑ p ∈ A, w p) + 2 * (∑ j ∈ T, min (w (u j)) (w (v j))) ≤ ∑ p, w p := by
  let A := univ.filter fun p => site p.1 = site (R p).1
  refine ⟨A,?_,?_⟩
  · exact connects_of_groups (fun f hf => h.inside f fun p hp =>
      hf p (mem_filter.mpr ⟨mem_univ _,hp⟩)) h.same T hc
  have hA : ∑ p ∈ A, w p = 0 := sum_eq_zero fun p hp => hz p (mem_filter.mp hp).2
  rw [hA,mul_zero,zero_add,h.sum_pairs w hz,mul_sum]
  refine (sum_le_sum (s := T) (g := fun j => w (u j) + w (v j)) fun j _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => add_nonneg (hw _) (hw _))
  rw [two_mul]
  exact add_le_add (min_le_left _ _) (min_le_right _ _)

/-- Interior edges are free. A pair outside the support needs no repair. -/
theorem Doubled.free_price (h : Doubled R u v site) (hl : LocalCircuit R u v site)
    (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p)
    (hz : ∀ p, site p.1 = site (R p).1 → w p = 0)
    {s t : J → 𝔽} (hs : Conserved R u site s) (ht : Conserved R u site t)
    (hc : ∀ g : B → 𝔽,
      (∀ j, s j = 1 ∨ t j = 1 → g (site (u j).1) = g (site (R (u j)).1)) →
      ∀ i l, g (site i) = g (site l)) :
    ∃ D : Fin 3 → Finset I, (∀ i, (univ.filter fun k => i ∈ D k).card = 2) ∧
      (∑ k, cheaper R U w (D k)) ≤ 2 * ∑ p, w p := by
  let T := univ.filter fun j => s j = 1 ∨ t j = 1
  obtain ⟨A,hA,hb⟩ := h.free_budget hw hz T fun g hg =>
    hc g fun j hj => hg j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  exact h.spanning_price hl hr hU hw hs ht T (fun _ hj => (mem_filter.mp hj).2) hA hb

theorem alternate_change (hU : Columns R U) (p) :
    change R (fun a => code U univ (R a)) p = 1 := by
  simpa only [change,Equiv.apply_symm_apply,mem_univ,if_true,CharTwo.sub_eq_add]
    using code_step hU univ p

omit [Fintype B] in
/-- One connected even set suffices for all local circuit structures. -/
theorem Doubled.even_price (h : Doubled R u v site)
    (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p)
    (hz : ∀ p, site p.1 = site (R p).1 → w p = 0)
    {s : J → 𝔽} (hs : Conserved R u site s)
    (hc : ∀ g : B → 𝔽,
      (∀ j, s j = 1 → g (site (u j).1) = g (site (R (u j)).1)) →
      ∀ i l, g (site i) = g (site l)) :
    ∃ D : Fin 3 → Finset I, (∀ i, (univ.filter fun k => i ∈ D k).card = 2) ∧
      (∑ k, cheaper R U w (D k)) ≤ 2 * ∑ p, w p := by
  let T := univ.filter fun j => s j = 1
  obtain ⟨A,hA,hb⟩ := h.free_budget hw hz T fun g hg =>
    hc g fun j hj => hg j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  obtain ⟨x,hx,hxs⟩ := h.lift hs
  let y (p) := code U univ (R p)
  have hy (p) : change R y p = 1 := alternate_change hU p
  have hy' : balanced R y := fun i => (hy _).trans (hy _).symm
  obtain ⟨z,hz⟩ := three_of_sets (u := fun j : ↥T => u j.val) (v := fun j => v j.val)
    hx hy' (fun i => .inr (hy _)) fun j => .inl ((hxs j.val).trans (mem_filter.mp j.property).2)
  refine hz.price hr hU hw hA ?_
  rw [← sum_attach T (fun j => min (w (u j)) (w (v j)))] at hb
  exact hb

#print axioms Doubled.even_price
#print axioms Doubled.spanning_price
#print axioms Doubled.free_price

end
end RailBridge.Pairs
