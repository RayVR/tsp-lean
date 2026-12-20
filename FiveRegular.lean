import FiveBridges
import FiveBridgeMean
import FiveExpansion
import ConnectedSides

/-!
# Pentagon expansions of simple five-regular graphs

Each nontrivial site cut needs five or more rails.
The proof uses a perfect matching and two links in each triple.
The bound charges six fifths of the rail cost and two thirds of the side cost.
-/

namespace CircuitSwitch
open Finset RailBridge RailBridge.Subdivision RailMixture FractionalCuts
open TourCertificate TSPRealTours

variable {I E W : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W]
    (p : (E × Bool) ≃ (I × Fin 5))
    (C : Equiv.Perm (E × Bool)) (hc : ∀ z, p (C z) = ((p z).1,(p z).2 + 1))
    (hs : Simple (fun z => (p z).1))
    (h5 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      5 ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f)

include hc hs h5

/-- Each metric has a tour at this cost for each cyclic order of the ports. -/
theorem regular_pentagon_metric [Nontrivial W] (r : W) (L : E → List W)
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (c : W → W → ℝ) (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      6/5 * (∑ e, line c (L e)) + 2/3 * portSum r L C c := by
  obtain ⟨e,_⟩ := hcover r
  letI : Nonempty I := ⟨(p (e,false)).1⟩
  obtain ⟨J,_,_,M,hm,hf⟩ :=
    CyclePorts.odd_matching_law (by decide : Odd 5) p hs.no_loop h5
  have hh (j i) : ∃ a, ∀ k, (p.symm (i,k)).1 ∈ M j ↔ k = a := by
    obtain ⟨a,ha,hu⟩ := hm j i
    exact ⟨a,fun k => ⟨hu k,fun h => h ▸ ha⟩⟩
  choose a ha using hh
  obtain ⟨j,hj⟩ := bridge_matching p M a ha hf (fun e => line c (L e)) (sidePrice p r L c)
  rw [sum_sidePrice p C hc] at hj
  have hmark := rotate_marked p (a j) (ha j)
  obtain ⟨l,hl,hcost⟩ := hmark.tour r L hcover hL c cs cz ct
    (∑ i, bridgeCharge (sidePrice p r L c i) (a j i)) (fun w hw => by
      have hq : (fun z => ((rotate p (a j)).symm z).1) = fun z => (p z).1 := rfl
      have hs' : Simple (fun z => ((rotate p (a j)).symm z).1) := hq.symm ▸ hs
      simpa only [bridgeCharge, price, fee, hw, zero_add, add_zero] using
        hmark.bridges hs' h5 w)
  exact ⟨l,hl,by linarith only [hcost,hj]⟩

/-- One list of tours works for all metrics. The walks before shortcuts have exact edge counts. -/
theorem regular_pentagon_expansion (r : W) (L : E → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W) :
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h4 := CyclePorts.four_sides_of_cut p C hc hs.no_loop h5
  apply CyclePorts.expansion_of_bound C (distinct_rails p C hc hs.no_loop) h4
    r L hall hdisj hcover hL hcard
  intro c cs cz ct
  obtain ⟨l,hl,hcost⟩ := regular_pentagon_metric p C hc hs h5 r L hcover hL c cs cz ct
  have hn (u v) : 0 ≤ c u v := by
    have h := ct u v u
    rw [cz,cs v u] at h
    linarith
  have hR : 0 ≤ ∑ e, line c (L e) := sum_nonneg fun e _ => line_nonneg c hn (L e)
  exact ⟨l,hl,by linarith only [hcost,hR]⟩

#print axioms regular_pentagon_metric
#print axioms regular_pentagon_expansion

end CircuitSwitch
