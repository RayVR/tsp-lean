import PentagonTours
import PinnedMatching
import ConnectedSides
import WideSeparation

/-!
# Fixed tour lists on pentagon expansions

The simple site graph must stay connected after the removal of any two sites.
For edge connectivity four, each rail has mean multiplicity six fifths.
For edge connectivity three, a perfect matching must contain the rails of all three-edge cuts.
Its rails have mean multiplicity four thirds. The other rails have mean multiplicity seven sixths.
-/

namespace CircuitSwitch
open Finset RailBridge RailBridge.Subdivision RailMixture FractionalCuts
open TourCertificate TSPRealTours

variable {I E W : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W]
    (p : (E × Bool) ≃ (I × Fin 5))
    (C : Equiv.Perm (E × Bool)) (hc : ∀ z, p (C z) = ((p z).1,(p z).2 + 1))
    (hs : Simple (fun z => (p z).1))
    (ha : After (fun z => (p z).1) ∅)

include hc hs

/-- A five-edge cut bound suffices. A four-edge bound suffices with three-vertex connectivity. -/
theorem uniform_pentagon_tours [Nontrivial W]
    (h : (∀ f : I → Bool, PathSubtour.Nonconstant f →
      5 ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f) ∨
      (After (fun z => (p z).1) ∅ ∧ ∀ f : I → Bool, PathSubtour.Nonconstant f →
        4 ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f))
    (r : W) (L : E → List W) (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length) :
    (∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (l : K → List W), (∀ b, IsTour r (l b)) ∧
      ∀ c : W → W → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v z, c u z ≤ c u v + c v z) →
      (∑ b, pathCost c r (l b) r) ≤ (Fintype.card K : ℝ) *
        ((∑ e, (1 + 1/5) * line c (L e)) + 2/3 * portSum r L C c)) := by
  have ha' : After (fun z => (p z).1) ∅ :=
    h.elim (after_of_wide (by decide : Odd 5) p) And.left
  have h4 (f : I → Bool) (hf : PathSubtour.Nonconstant f) :
      4 ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f :=
    h.elim (fun h5 => (by decide : 4 ≤ 5).trans (h5 f hf)) (fun hh => hh.2 f hf)
  obtain ⟨J,_,_,M,hm,hf⟩ := CyclePorts.odd_matching_law (by decide : Odd 5) p hs.no_loop h4
  refine pentagon_tours p C hc hs ha' M hm (fun _ => 1/5) ?_ (by intros; norm_num)
    (by intros; norm_num) r L hcover hL
  intro e
  have h' : 5 * ((univ.filter fun j => e ∈ M j).card : ℝ) = Fintype.card J := by
    exact_mod_cast hf e
  linarith

include ha

/-- The first list gives the sharper cost bound. The second gives the exact counts at four thirds. -/
theorem regular_pentagon_expansion
    (u : E → ℝ)
    (hu : (u = (fun _ => 1/5) ∧ ∀ f : I → Bool, PathSubtour.Nonconstant f →
      4 ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f) ∨
      (∃ A : Finset E, u = (fun e => if e ∈ A then 1/3 else 1/6) ∧
        Perfect (fun z => (p z).1) A ∧
        (∀ f : I → Bool, PathSubtour.Nonconstant f →
          3 ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f) ∧
        ∀ f : I → Bool, boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f = 3 →
          ∀ e, f (p (e,false)).1 ≠ f (p (e,true)).1 → e ∈ A))
    (r : W) (L : E → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W) :
    (∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (l : K → List W), (∀ b, IsTour r (l b)) ∧
      ∀ c : W → W → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v z, c u z ≤ c u v + c v z) →
      (∑ b, pathCost c r (l b) r) ≤ (Fintype.card K : ℝ) *
        ((∑ e, (1 + u e) * line c (L e)) + 2/3 * portSum r L C c)) ∧
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcap (e) : u e ≤ 1/3 := by
    rcases hu with ⟨rfl,_⟩ | ⟨A,rfl,_⟩
    · norm_num
    · by_cases he : e ∈ A <;> norm_num [he]
  have hlist :
    (∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (l : K → List W), (∀ b, IsTour r (l b)) ∧
      ∀ c : W → W → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v z, c u z ≤ c u v + c v z) →
      (∑ b, pathCost c r (l b) r) ≤ (Fintype.card K : ℝ) *
        ((∑ e, (1 + u e) * line c (L e)) + 2/3 * portSum r L C c)) := by
    rcases hu with ⟨rfl,h4⟩ | ⟨A,rfl,hA,h3,hcut⟩
    · exact uniform_pentagon_tours p C hc hs (.inr ⟨ha,h4⟩) r L hcover hL
    · obtain ⟨J,_,_,M,hm,hf,hpair⟩ := pinned_law p hs A hA h3 hcut
      exact pentagon_tours p C hc hs ha M hm _ hf hcap hpair r L hcover hL
  refine ⟨hlist,?_⟩
  obtain ⟨K,_,_,l,hl,hcost⟩ := hlist
  have h4 := CyclePorts.four_sides_of_cut p C hc hs.no_loop ha
  apply CyclePorts.expansion_of_bound C (distinct_rails p C hc hs.no_loop) h4
    r L hall hdisj hcover hL hcard
  intro c cs cz ct
  let B := (∑ e, (1 + u e) * line c (L e)) + 2/3 * portSum r L C c
  have hmean : (∑ b, pathCost c r (l b) r) ≤ ∑ _b : K, B := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact hcost c cs cz ct
  obtain ⟨b,_,hb⟩ := exists_le_of_sum_le univ_nonempty hmean
  have hn (v w) : 0 ≤ c v w := by
    have h := ct v w v
    rw [cz,cs w v] at h
    linarith
  have hR : (∑ e, (1 + u e) * line c (L e)) ≤ 4/3 * ∑ e, line c (L e) := by
    rw [mul_sum]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (by linarith [hcap e])
      (line_nonneg c hn (L e))
  exact ⟨l b,hl b,hb.trans (by unfold B; linarith only [hR])⟩

#print axioms uniform_pentagon_tours
#print axioms regular_pentagon_expansion

end CircuitSwitch
