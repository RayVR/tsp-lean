import InternalJoin
import SwitchedParity
import RootedSwitch
import CircleCapacity
import LinkedPrice
import LinkedParity

/-!
# A tour with a parity correction on selected circles

The switches give a tree after contraction of the components of the single links.
The single links between selected circles give an even cut count there.
Thus the parity correction only needs matching and heavy edges on selected circles.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {M H L : W → W} {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hcomm hv hw

/-- A forest of switches and an even set of links give one metric tour.
Each selected circle can lose one additional heavy edge. -/
theorem circle_tour (U : Finset F) (S T : Finset I) (D : Finset (I × Bool))
    (hDS : ∀ x ∈ D, x.1 ∉ S)
    (hd : ∀ x ∈ D, pi (v (x.1,x.2,false)) ∈ U)
    (hone : ∀ x ∈ D, ∀ y ∈ D, pi (v (x.1,x.2,false)) = pi (v (y.1,y.2,false)) → x = y)
    (hforest : ∀ R ⊆ S, R.Nonempty → ∃ g : F → Bool,
      (∀ i ∈ T, g (squareEnds v pi i).1 = g (squareEnds v pi i).2) ∧
      Odd (R.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hconn : RailBridge.Connected (squareEnds v pi) (S ∪ T))
    (hT : ∀ i ∈ T, (squareEnds v pi i).1 ∈ U ∧ (squareEnds v pi i).2 ∈ U)
    (heven : ∀ g : F → Bool, Even (T.filter fun i =>
      g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (r : W) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q t, c p t ≤ c p q + c q t) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ circlePrice pi v M U S T D c := by
  haveI : Nontrivial W := ⟨M r, r, hM.2 r⟩
  obtain ⟨E, _, m, hmi, hinv, hm⟩ := fiber_match_edges hM hMi
  obtain ⟨b, hb, hcost⟩ := square_light_edges hHi hv id T c
  have hpi : ∀ i t, pi (v (i,t,false)) = pi (v (i,t,true)) :=
    fun i t => by simpa [hv] using (hHi (v (i,t,false))).symm
  obtain ⟨hsym, hdiag, hnonneg⟩ := circle_capacity_valid hM hH hMi hHi U
  have hi : ∀ i j, pi i ≠ pi j → circleCapacity pi U M H i j = 0 := by
    intro i j hij
    simp [circleCapacity, table_zero_eq_zero_of_ne_pi hMi hHi hij]
  have ho : ∀ f : W → Bool,
      Odd (univ.filter fun e =>
        f (linkedEdges v m S T D b e).1 ≠ f (linkedEdges v m S T D b e).2).card →
      2 ≤ cutWeight (circleCapacity pi U M H) (univ.filter fun p => f p) := by
    intro f hodd
    rcases circle_capacity_cut hM hH hL hMi hHi he hc hcomm hv hw U f with h | ⟨g,hg⟩
    · exact h
    have hh := linked_even hM m hm U S T D hDS hd hT heven b hb hpi f g hg
    exact (Nat.not_odd_iff_even.mpr hh hodd).elim
  have ht := odd_cut_internal (linkedEdges v m S T D b) pi
    (circleCapacity pi U M H) hsym hdiag hnonneg hi ho r c cs cz ct
  suffices hcl' : ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (∑ e, c (linkedEdges v m S T D b e).1 (linkedEdges v m S T D b e).2) +
        objective c (circleCapacity pi U M H) / 2 by
    obtain ⟨l, hl, hcl⟩ := hcl'
    rw [circle_capacity_cost hMi hHi hv U c cs] at hcl
    exact ⟨l, hl, hcl.trans (linked_price m U S T D b c (hm c cs) hcost)⟩
  apply ht
  intro J _ a ha hpar f hf
  have hs' := switched_constant m hmi S T D b hb hpi hforest a ha hpar f hf
  refine rooted_switch_connected hs hM hMi hHi hc hv S T D hone hconn b hb f
    (hinv f fun e => hf (.inl (.inl e))) ?_ ?_ ?_ hs'
  · intro x hxs hxd
    exact hf (.inl (.inr (.inl ⟨x, mem_filter.mpr ⟨mem_univ _, hxs, hxd⟩⟩)))
  · intro i hsi d
    exact hf (.inl (.inr (.inr (.inl (⟨i,hsi⟩,d)))))
  · exact fun i => hf (.inl (.inr (.inr (.inr i))))

#print axioms circle_tour

end FundamentalMatch
