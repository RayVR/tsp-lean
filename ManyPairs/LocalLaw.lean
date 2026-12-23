import ManyPairs.LocalStars
import ManyPairs.LocalParity

/-!
# Local parity before and after a split
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

variable {J : Type} [Fintype J] [DecidableEq J]
    {k : ℕ} {p : E → ℕ} {z : J → ℕ} {v : J → V} {M : J → Finset E}

omit [Fintype J] [DecidableEq J] in
theorem all_local (hg : Quartic g)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hz : ∀ j, z j ≤ k)
    (hr : ∀ x, (∀ j, v j ≠ x) → LocalParity k p (star g x))
    (ht : ∀ j, PairTriangle k p (M j) (z j) ∧
      PairTriangle k p (star g (v j) \ M j) (z j))
    (x : V) : LocalParity k p (star g x) := by
  by_cases hx : ∀ j, v j ≠ x
  · exact hr x hx
  simp only [not_forall,ne_eq,not_not] at hx
  obtain ⟨j,rfl⟩ := hx
  exact (ht j).1.join (ht j).2 (hm j).1 (hm j).2 (hg.degree _) (hz j)

theorem split_local (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : Quartic g)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v)
    (hr : ∀ x, (∀ j, v j ≠ x) → LocalParity k p (star g x))
    (ht : ∀ j, PairTriangle k p (M j) (z j) ∧
      PairTriangle k p (star g (v j) \ M j) (z j))
    (x : V ⊕ J) : LocalParity k (Sum.elim p z) (star (manySplit g v M) x) := by
  rcases x with x | j
  · by_cases hx : ∀ j, v j ≠ x
    · rw [manySplit_full_star hl v M x hx]
      exact (hr x hx).left z
    simp only [not_forall,ne_eq,not_not] at hx
    obtain ⟨j,rfl⟩ := hx
    rw [manySplit_other_star hl v M hv j]
    exact (ht j).2.half (by rw [card_sdiff (hm j).1,hg.degree,(hm j).2]) z j rfl
  · rw [manySplit_mark_star hl v M hm hv j]
    exact (ht j).1.half (hm j).2 z j rfl

#print axioms all_local
#print axioms split_local

/-- The physical columns prescribe edge counts.
The connectors prescribe how often the two edges of each pair disagree. -/
theorem split_cut_rates [Fintype V] (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hk : 0 < k) (hp : ∀ e, p e ≤ k) (hz : ∀ j, z j ≤ k)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v)
    (hc : ∀ f : V ⊕ J → Bool, PathSubtour.Nonconstant f →
      LocalParity k (Sum.elim p z) (univ.filter fun a =>
        f (manySplit g v M a).1 ≠ f (manySplit g v M a).2)) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (k*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      ∀ j, (∑ i, if Odd (X i ∩ M j).card then 1 else 0) = q * z j := by
  have hcap (e : E ⊕ J) : Sum.elim p z e ≤ k := by
    cases e with
    | inl e => exact hp e
    | inr j => exact hz j
  have hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j) :=
    fun _ _ h h' => (h (hv h')).elim
  obtain ⟨q,hq,Y,he,hy⟩ :=
    parity_cut_rates (manySplit_loopless hl v M) k hk (Sum.elim p z) hcap (by
      intro f F hF
      have hn : PathSubtour.Nonconstant f := by
        apply Classical.byContradiction
        intro hn
        have hsame (x y) : f x = f y := Classical.byContradiction fun h => hn ⟨x,y,h⟩
        have hj : ∀ x y, jump (f x) (f y) = 0 := fun x y => by simp [jump,hsame x y]
        simp only [hj,sum_const_zero] at hF
        exact (Nat.not_even_iff_odd.mpr hF) Even.zero
      exact (hc f hn).cut hF)
  refine ⟨q,hq,fun i => univ.filter fun e => Sum.inl e ∈ Y i,
    fun i => manySplit_project_edges _ v M (he i),?_,?_⟩
  · intro e
    simpa only [mem_filter,mem_univ,true_and,Sum.elim_inl] using hy (.inl e)
  · intro j
    have hj (i) := manySplit_project_pair (Y i) hl v M (fun j => (hm j).1) hd (he i) j
    simpa only [hj,Sum.elim_inr] using hy (.inr j)

#print axioms split_cut_rates

end
end RailBridge.Paired
