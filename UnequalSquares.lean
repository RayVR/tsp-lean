import RetainedSquares
import SquareLinear
import SquareCoordinates
import SquareFourThirds
import TourHull

/-!
# Four thirds for unequal squares

Each square has its own light weight in the interval [4/9, 1/2].
Each light side must connect different cycles of the unit and heavy matchings.
Round the full table to a convex combination of feasible half-weight square points.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

noncomputable section

variable {W F : Type} [Fintype W] [DecidableEq W] {M H L : W → W}

/-- A square can become two unit edges or keep all four sides at weight one half. -/
def roundings (M H L : W → W) : Set (W → W → ℝ) :=
  {x | (∃ b : W → ℝ, (∀ p, b p = 0 ∨ b p = 1/2) ∧
    x = fun p q => table M H L (b p) p q) ∧
    ∃ (K : Type) (_ : Fintype K) (u : K × Bool × Bool → W), SquareAxes.Point u x}

private theorem roundings_finite (M H L : W → W) : (roundings M H L).Finite := by
  have h : {b : W → ℝ | ∀ p, b p ∈ ({0,1/2} : Set ℝ)}.Finite :=
    Set.Finite.pi' fun _ => Set.toFinite _
  apply (h.image (fun b p q => table M H L (b p) p q)).subset
  rintro x ⟨⟨b,hb,rfl⟩,_⟩
  exact ⟨b,fun p => by simpa using hb p,rfl⟩

theorem rounded_hull {x : W → W → ℝ} (hx : SubtourFeasible x)
    (h : ∀ c : W → W → ℝ, ∃ y ∈ roundings M H L, objective c y ≤ objective c x) :
    x ∈ convexHull ℝ (roundings M H L) := by
  by_contra hn
  obtain ⟨f,t,ht,hsep⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
    (roundings_finite M H L).isCompact_convexHull.isClosed hn
  obtain ⟨c,_,hf⟩ := TourHull.cost_of_linear f
  obtain ⟨y,hy,hle⟩ := h c
  obtain ⟨_,_,_,hp⟩ := hy.2
  rw [hf y hp.feasible.symm,hf _ hx.symm] at hle
  exact (not_le_of_gt (ht.trans (hsep y (subset_convexHull ℝ _ hy)))) hle

theorem rounded_tour {x : W → W → ℝ} (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u)
    (h : ∃ y ∈ roundings M H L, objective c y ≤ objective c x) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c x := by
  obtain ⟨_,hy,hle⟩ := h
  obtain ⟨_,_,_,hp⟩ := hy.2
  obtain ⟨l,ht,hl⟩ := hp.four_thirds hn r c cs cz ct
  exact ⟨l,ht,hl.trans (mul_le_mul_of_nonneg_left hle (by norm_num))⟩

variable [Nonempty W] [Fintype F] [DecidableEq F] {pi : W → F}
    (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)

include hs hM hH hL hMH hML hHL hMi hHi he hc hcomm

/-- A square with two light sides of weight one half is fixed. -/
theorem round_squares_by_cut {I : Type} [Fintype I] [DecidableEq I]
    {v : (I × Bool × Bool) ≃ W}
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (k : ℕ) (hk : 3 ≤ k) (t : I → ℝ)
    (ha : ∀ i, 2 * ((k : ℝ)-1) / (k : ℝ)^2 ≤ t i) (hu : ∀ i, t i ≤ 1/2)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      ((univ.filter fun i => 2 * t i = 1).filter fun i =>
        g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card ≤ 1 →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (c : W → W → ℝ) :
    ∃ y ∈ roundings M H L, objective c y ≤ objective c (squareTable v M H L t) := by
  letI : Nonempty F := Nonempty.map pi ‹Nonempty W›
  obtain ⟨b,hb,hbcut,hle⟩ := choose_squares v M H L pi c k hk t ha hu hcut
  have hy := (square_subtour_iff hs hM hH hL hMi hHi he hc hcomm hv hw b
      (fun i => by rcases hb i with h | h <;> norm_num [h])
      (fun i => by rcases hb i with h | h <;> norm_num [h])).mpr hbcut
  exact ⟨_,⟨⟨fun p => b (v.symm p).1,fun p => hb _,rfl⟩,
    retained_squares hMH hML hHL hv hw (fun i => (hb i).imp_right Or.inl) hy⟩,hle⟩

variable {a : W → ℝ}
    (ha : ∀ p, 4/9 ≤ a p) (hu : ∀ p, a p ≤ 1/2)
    (haH : ∀ p, a (H p) = a p) (haL : ∀ p, a (L p) = a p)
    (hx : SubtourFeasible (fun p q => table M H L (a p) p q))

include ha hu haH haL hx

/-- For each signed cost, select a feasible set of squares to keep. -/
theorem round_squares (c : W → W → ℝ) :
    ∃ y ∈ roundings M H L, objective c y ≤ objective c (fun p q => table M H L (a p) p q) := by
  classical
  obtain ⟨I,_,v,hv,hw⟩ := square_coordinates hH hL hHL hcomm
  let t := fun i => a (v (i,false,false))
  have hr (p) : t (v.symm p).1 = a p := by
    obtain ⟨⟨i,b,d⟩,rfl⟩ := v.surjective p
    rw [v.symm_apply_apply]
    have hh (r) : a (v (i,r,true)) = a (v (i,r,false)) := by
      simpa [hv] using haH (v (i,r,false))
    have hl : a (v (i,true,false)) = a (v (i,false,false)) := by
      simpa [hw] using haL (v (i,false,false))
    cases b <;> cases d <;> simp [t,hh,hl]
  have htab : squareTable v M H L t = fun p q => table M H L (a p) p q := by
    funext p q
    simp only [squareTable,hr]
  have hlo (i) : 4/9 ≤ t i := ha _
  have hhi (i) : t i ≤ 1/2 := hu _
  have hcut := (square_subtour_iff hs hM hH hL hMi hHi he hc hcomm hv hw t
      (fun i => by linarith [hlo i]) hhi).mp (htab.symm ▸ hx)
  rw [← htab]
  refine round_squares_by_cut hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw
    3 le_rfl t (fun i => by norm_num; linarith [hlo i]) hhi ?_ c
  exact RailBridge.three_of_weights _ (fun i => 2 * t i) (fun i => by
    change 2 * t i ≤ 1
    linarith [hhi i]) hcut

/-- One convex decomposition applies to all costs. -/
theorem square_hull :
    (fun p q => table M H L (a p) p q) ∈ convexHull ℝ (roundings M H L) := by
  exact rounded_hull hx
    (round_squares hs hM hH hL hMH hML hHL hMi hHi he hc hcomm ha hu haH haL hx)

theorem unequal_four_thirds (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      4/3 * objective c (fun p q => table M H L (a p) p q) := by
  exact rounded_tour hn r c cs cz ct
    (round_squares hs hM hH hL hMH hML hHL hMi hHi he hc hcomm ha hu haH haL hx c)

#print axioms square_hull
#print axioms unequal_four_thirds

end
end FundamentalMatch
