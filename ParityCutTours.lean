import SimpleCoverLift
import DoubledLift
import SplitSuffices
import UniformTripleTours

/-!
# Connected parity cuts and integral tour projections

The two universal assertions are equivalent. For the tour assertion
one cycle through the ports of a simple bipartite graph suffices.
The two directions can use different graphs.
-/

namespace RailBridge

open Finset FractionalCuts Subdivision LineCore TSPRealTours

namespace Subdivision.Doubled

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {R : Equiv.Perm (I × Bool)}

/-- For the same rotation, the ordinary condition on arbitrarily long
doubled paths is equivalent to the tour test at all lengths from two onward. -/
theorem parity_cut_iff_tours (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ z : I → Bool, PathSubtour.Nonconstant z →
      4 ≤ (univ.filter fun p : I × Bool => z p.1 ≠ z (R p).1).card) :
    (∀ N, ∃ n ≥ N, ConnectedParityCut (graph R n)) ↔ ∀ n, Triangles.InHull R n := by
  constructor
  · intro h n
    obtain ⟨k,hk,f,hf⟩ := simple_of_unbounded hR h
    obtain ⟨U,m,hu,_,hi,ho,hp⟩ := Triangles.uniform_packing hR h4 hk hf n
    let r : City I (n+2) := (Classical.arbitrary I,0)
    exact ⟨r,U,m,hu,hi,ho,(hp r).1⟩
  intro h N
  obtain ⟨k,hk,f,hf⟩ := Triangles.simple_of_unbounded (R := R) hR
    (fun n => ⟨n,le_rfl,h n⟩)
  exact ⟨N,le_rfl,connected_parity_cut_iff.mpr ⟨k,hk,cover_of_simple hR hf N⟩⟩

end Subdivision.Doubled

/-- At a fixed number of rows the universal port requirement adds no cost.
For that requirement one cap cycle on a simple bipartite graph suffices. -/
theorem fixed_cover_iff_single {k : ℕ} :
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] (g : E → V × V),
      Paired.Quartic g → (∀ e, (g e).1 ≠ (g e).2) → SimpleCover g k) ↔
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      Function.Injective (fun p => s(p.1,(R p).1)) →
      (∃ z : I → Bool, ∀ p, z p.1 ≠ z (R p).1) →
      (∀ z : I × Bool → Bool, (∀ p, z p = z (R p)) → ∀ p q, z p = z q) →
      (∀ z : I → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p : I × Bool => z p.1 ≠ z (R p).1).card) →
      ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f) := by
  constructor
  · intro h I _ _ _ R hR _ _ _ h4
    exact Doubled.simple_of_cover hR (Nat.lt_succ_self k)
      (h _ _ _ (Doubled.quartic (by omega) hR h4) (Doubled.loopless hR))
  intro h V E _ _ _ _ g hg hl
  obtain ⟨W,_,_,A,hcard,hA,hi,hz,hs,h4,hc⟩ := hg.single_cover hl
  letI : Nonempty W := Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := V); omega)
  obtain ⟨f,hf⟩ := h W A hA hi hz hs h4
  exact hc k (hf.cover hA)

/-- The universal connected parity-cut condition at one third is equivalent to
tour membership for an integral family with one simple bipartite rotation.
Only arbitrarily large common lengths occur in the hypothesis. -/
theorem parity_cut_iff_single_tours :
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] (g : E → V × V),
      Paired.Quartic g → (∀ e, (g e).1 ≠ (g e).2) → ConnectedParityCut g) ↔
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      Function.Injective (fun p => s(p.1,(R p).1)) →
      (∃ z : I → Bool, ∀ p, z p.1 ≠ z (R p).1) →
      (∀ z : I × Bool → Bool, (∀ p, z p = z (R p)) → ∀ p q, z p = z q) →
      (∀ z : I → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p : I × Bool => z p.1 ≠ z (R p).1).card) →
      ∀ N, ∃ n ≥ N, Triangles.InHull R n) := by
  constructor
  · intro h I _ _ _ R hR _ _ _ h4 N
    refine ⟨N,le_rfl,(Doubled.parity_cut_iff_tours hR h4).mp ?_ N⟩
    exact fun m => ⟨m+1,by omega,h _ _ _ (Doubled.quartic (by omega) hR h4)
      (Doubled.loopless hR)⟩
  intro h V E _ _ _ _ g hg hl
  obtain ⟨W,_,_,A,hcard,hA,hi,hz,hs,h4,hc⟩ := hg.single_cover hl
  letI : Nonempty W := Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := V); omega)
  obtain ⟨k,hk,f,hf⟩ := Triangles.simple_of_unbounded hA (h W A hA hi hz hs h4)
  exact connected_parity_cut_iff.mpr ⟨k,hk,hc k (hf.cover hA)⟩

/-- The connected parity-cut condition on all loopless quartic graphs of
minimum cut four would give the half-integral metric bound. -/
theorem half_integral_of_parity_cut
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] (g : E → V × V),
      Paired.Quartic g → (∀ e, (g e).1 ≠ (g e).2) → ConnectedParityCut g)
    {V : Type} [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V)
    (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hd : ∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = m)
    (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hp : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  refine half_integral_iff_split.mpr ?_ V hn r x hx hd c hs hz hp ht
  intro I _ _ _ R hR h4
  obtain ⟨k,hk,f,hf⟩ := Doubled.simple_of_unbounded (R := R) hR
    (fun m => ⟨m+1,by omega,h _ _ _ (Doubled.quartic (by omega) hR h4)
      (Doubled.loopless hR)⟩)
  exact ⟨k,hk,hf.splitCover⟩

#print axioms Subdivision.Doubled.parity_cut_iff_tours
#print axioms fixed_cover_iff_single
#print axioms parity_cut_iff_single_tours
#print axioms half_integral_of_parity_cut

end RailBridge
