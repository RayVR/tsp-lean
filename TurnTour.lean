import LinkBoundary
import TurnState
import LinkConnected
import ParityTour

/-!
# One chord at each active circle

The chord connects two selected ports after the removal of one heavy edge.
The end sums modulo two give parity, and the switches give connectivity.
-/

namespace FundamentalMatch

open Finset TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {v : (I × Bool × Bool) ≃ W}
    {M H : W → W} {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))

include hs hM hMi hHi hc hv

theorem turn_tour {Z : Type} [Fintype Z] (S T : Finset I) (hst : Disjoint S T)
    (hforest : ∀ R ⊆ S, R.Nonempty → ∃ g : F → Bool,
      (∀ i ∈ T, g (squareEnds v pi i).1 = g (squareEnds v pi i).2) ∧
      Odd (R.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hconn : RailBridge.Connected (squareEnds v pi) (S ∪ T))
    (ρ : Z → F)
    (hρ : Function.Injective ρ) (A B : Z → I × Bool)
    (hA : ∀ z, (A z).1 ∈ T ∧ pi (v ((A z).1,(A z).2,false)) = ρ z)
    (hB : ∀ z, (B z).1 ∈ T ∧ pi (v ((B z).1,(B z).2,false)) = ρ z)
    (hr : ∀ f : I × Bool → ZMod 2, (∑ i : ↥T, (f (i.val,false) + f (i.val,true))) =
      ∑ z, (f (A z) + f (B z)))
    (q : I → Bool) (r : W) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (∑ p, c p (M p)) / 2 +
      (∑ x : I × Bool, c (v (x.1,x.2,false)) (v (x.1,x.2,true))) +
      (∑ i ∈ S, ∑ d, c (v (i,false,d)) (v (i,true,d))) +
      (∑ i : ↥T, c (v (i.val,false,q i.val)) (v (i.val,true,q i.val))) +
      ∑ z, turnFee (fun x : I × Bool => fun d => v (x.1,x.2,d)) c
        (A z) (B z) (q (A z).1) (q (B z).1) := by
  classical
  haveI : Nontrivial W := ⟨M r, r, hM.2 r⟩
  obtain ⟨E, _, m, hmi, hinv, hm⟩ := fiber_match_edges hM hMi
  have hpi : ∀ i t, pi (v (i,t,false)) = pi (v (i,t,true)) :=
    fun i t => by simpa [hv] using (hHi (v (i,t,false))).symm
  obtain ⟨D, u, hdt, hone, hu, hzero, hfee⟩ := turn_state v pi T ρ hρ A B hpi hA hB hr q c cs ct
  have hds : ∀ x ∈ D, x.1 ∉ S :=
    fun x hx hs' => disjoint_left.mp hst hs' (hdt x hx)
  let b : ↥T → W × W := fun i => (v (i.val,false,q i.val), v (i.val,true,q i.val))
  have hb : ∀ i, (pi (b i).1, pi (b i).2) = squareEnds v pi i.val := by
    intro i
    dsimp [b, squareEnds]
    cases q i.val
    · rfl
    · rw [hpi, hpi i.val true]
  let d := linkedEdges v m S T D b
  have hpar : ∀ f : W → ZMod 2,
      (∑ e, (f (Sum.elim d u e).1 + f (Sum.elim d u e).2)) = 0 := by
    intro f
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, d]
    rw [link_boundary v hM m hm S T D hds b f]
    exact hzero f
  obtain ⟨l, hl, hcost⟩ := RailBridge.parity_tour r (Sum.elim d u) hpar
    (linked_connected hs hM hMi hHi hc hv m hmi hinv S T D hone hforest hconn b hb u hu hpar)
  refine ⟨l, hl, (hcost c cs cz ct).trans ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, d]
  have hn : ∀ x y, 0 ≤ c x y := fun x y => by linarith [ct x y x, cs x y, cz x]
  have hh := link_budget v (M := M) m S T D hds b c hn (hm c cs)
  simp only [b] at hh ⊢
  linarith only [hh, hfee]

#print axioms turn_tour

end FundamentalMatch
