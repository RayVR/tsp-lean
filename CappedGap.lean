import CappedWitness
import CappedStructure
import CappedLower
import CappedUpper
import RailRates
import GraphicTour

/-!
The three rails have equal length. Each end has a triangle.
Each interior vertex has degree two. Each of the six endpoint vertices has degree three.
The relaxation uses unordered pairs in the metric closure.
-/

namespace CappedRails

open TSPRealTours StandardSA

noncomputable local instance (h : ℕ) : DecidableRel (graph h).Adj := Classical.decRel _

/-- The explicit list and a shortest closed walk give the same optimum. -/
theorem optimum (h : ℕ) (hh : 3 ≤ h) :
    let c := GraphicTour.distance (graph h)
    IsTour (root h) (tour h) ∧
    pathCost c (root h) (tour h) (root h) = 4*(h:ℝ)+2 ∧
    (∀ a l, IsTour a l → 4*(h:ℝ)+2 ≤ pathCost c a l a) ∧
    IsLeast {b : ℝ | ∃ (a : City h) (w : (graph h).Walk a a),
      (∀ v, v ∈ w.support) ∧ (w.length : ℝ) = b} (4*(h:ℝ)+2) := by
  intro c
  have he : c = cost h := funext fun u => funext (distance h hh u)
  have hlo (a l) (ht : IsTour a l) : 4*(h:ℝ)+2 ≤ pathCost c a l a := by
    rw [he]
    exact tour_lower h Prod.fst (fun v : City h => v.2.val) hh
      (fun u => Nat.le_of_lt_succ u.2.2)
      (fun i j hj => ⟨(i,⟨j,Nat.lt_succ_of_le hj⟩),rfl,rfl⟩) ht
  have hhi : pathCost c (root h) (tour h) (root h) = 4*(h:ℝ)+2 := by
    rw [he,tour_cost h hh]
  obtain ⟨w,hw,hwc,hwlo⟩ := GraphicTour.walk_optimum_of_tour (connected h hh)
    _ hlo (tour_isTour h) hhi
  refine ⟨tour_isTour h,hhi,hlo,⟨⟨root h,w,hw,hwc⟩,?_⟩⟩
  rintro _ ⟨a,q,hq,rfl⟩
  exact hwlo q hq

/-- A fixed improvement on four thirds needs a square-root number of signed rounds.
The fourth-root bound for sums of squares holds on the same graph with the same fractional matrix. -/
theorem gap (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      let G := graph H
      let n := 3*(H+1)
      G.Connected ∧ (∀ u, G.degree u ≤ 3) ∧ (∀ u, (G.induce {v | v ≠ u}).Connected) ∧
      IsLeast {b : ℝ | ∃ (a : City H) (w : G.Walk a a),
        (∀ v, v ∈ w.support) ∧ (w.length : ℝ) = b} (4*(H:ℝ)+2) ∧
      ∀ e : Fin n ≃ City H,
        let c := fun u v => GraphicTour.distance G (e u) (e v)
        IsTour (e.symm (root H)) ((tour H).map e.symm) ∧
        pathCost c (e.symm (root H)) ((tour H).map e.symm) (e.symm (root H)) = 4*(H:ℝ)+2 ∧
        (∀ a l, IsTour a l → 4*(H:ℝ)+2 ≤ pathCost c a l a) ∧
        ∃ x : Fin n → Fin n → ℝ, (n:ℝ) ≤ objective c x ∧
          (4/3 - ε) * objective c x < 4*(H:ℝ)+2 ∧
          (∀ t : ℕ, (t:ℝ)^2 ≤ δ*n → ∃ y, Feasible t y ∧ projection y = x) ∧
          (∀ r : ℕ, 1 ≤ r → (r:ℝ)^4 ≤ δ*n → ∃ y, StandardSOS.Feasible r y ∧ projection y = x) := by
  obtain ⟨δ,hδ,N,hN⟩ := RailRates.levels ε hε
  refine ⟨δ,hδ,N,?_⟩
  intro H hn G n
  obtain ⟨d,k,hH,hk,hkd,hd₂,hk₄,herr,_⟩ := hN H hn
  have hh : 3 ≤ H := by omega
  have hc := connected H hh
  obtain ⟨ht,hcost,hl,hw⟩ := optimum H hh
  refine ⟨hc,degree_le_three hh,connected_delete hh,hw,?_⟩
  intro e c
  refine ⟨SAPrismGauge.isTour_comap e ht,
    (SAPrismGauge.pathCost_comap e _ _ _ _).trans hcost,?_,?_⟩
  · intro a l h
    have h' := hl _ _ (SAPrismGauge.isTour_comap e.symm h)
    rw [← SAPrismGauge.pathCost_comap e _ _ _ _] at h'
    simpa [c,G,List.map_map,Function.comp_def] using h'
  obtain ⟨x,hx,ha,hq⟩ := witness H d hH e
  have hn' : (n:ℝ) = 3*((H:ℝ)+1) := by unfold n; push_cast; rfl
  have hx₀ : (n:ℝ) ≤ objective c x := by
    obtain ⟨y,hy,rfl⟩ := ha 0 (by omega)
    simpa only [Fintype.card_fin] using GraphHierarchy.lower c (fun u v h => by
      change (1 : ℝ) ≤ ((graph H).dist _ _ : ℝ)
      exact_mod_cast hc.pos_dist_of_ne (e.injective.ne h)) hy
  refine ⟨x,hx₀,?_,?_,?_⟩
  · change objective c x ≤ _ at hx
    have h₁ : (H:ℝ) ≤ objective c x := by linarith
    have herr₀ : 0 ≤ 12*(22*(d:ℝ)+9)*(44*d+17) := by positivity
    linarith only [hx,herr,herr₀,mul_le_mul_of_nonneg_left h₁ hε.le]
  · intro t ht
    rw [hn'] at ht
    have h : t^2 ≤ d^2 := by exact_mod_cast ht.trans hd₂
    apply ha
    nlinarith
  · intro r hr hr'
    rw [hn'] at hr'
    have h : r^4 ≤ k^4 := by exact_mod_cast hr'.trans hk₄
    have hle := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp h
    exact hq k hk (by omega) r hr (by omega)

#print axioms optimum
#print axioms gap

end CappedRails
