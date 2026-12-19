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

variable [Nonempty W] [Fintype F] [DecidableEq F] {pi : W → F} {a : W → ℝ}
    (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (ha : ∀ p, 4/9 ≤ a p) (hu : ∀ p, a p ≤ 1/2)
    (haH : ∀ p, a (H p) = a p) (haL : ∀ p, a (L p) = a p)
    (hx : SubtourFeasible (fun p q => table M H L (a p) p q))

include hs hM hH hL hMH hML hHL hMi hHi he hc hcomm ha hu haH haL hx

/-- For each signed cost, select a feasible set of squares to keep. -/
theorem round_squares (c : W → W → ℝ) :
    ∃ y ∈ roundings M H L, objective c y ≤ objective c (fun p q => table M H L (a p) p q) := by
  classical
  letI : Nonempty F := Nonempty.map pi ‹Nonempty W›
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
  obtain ⟨b,hb,hk,hle⟩ := choose_squares v M H L pi c t hlo hhi hcut
  have hy := (square_subtour_iff hs hM hH hL hMi hHi he hc hcomm hv hw b
      (fun i => by rcases hb i with h | h <;> norm_num [h])
      (fun i => by rcases hb i with h | h <;> norm_num [h])).mpr hk
  rw [htab] at hle
  exact ⟨_,⟨⟨fun p => b (v.symm p).1,fun p => hb _,rfl⟩,
    retained_squares hMH hML hHL hv hw hb hy⟩,hle⟩

/-- One convex decomposition applies to all costs. -/
theorem square_hull :
    (fun p q => table M H L (a p) p q) ∈ convexHull ℝ (roundings M H L) := by
  by_contra hn
  obtain ⟨f,t,ht,hsep⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
    (roundings_finite M H L).isCompact_convexHull.isClosed hn
  obtain ⟨c,_,hf⟩ := TourHull.cost_of_linear f
  obtain ⟨y,hy,hle⟩ :=
    round_squares hs hM hH hL hMH hML hHL hMi hHi he hc hcomm ha hu haH haL hx c
  obtain ⟨_,_,_,hp⟩ := hy.2
  rw [hf y hp.feasible.symm,hf _ hx.symm] at hle
  exact (not_le_of_gt (ht.trans (hsep y (subset_convexHull ℝ _ hy)))) hle

theorem unequal_four_thirds (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      4/3 * objective c (fun p q => table M H L (a p) p q) := by
  obtain ⟨y,hy,hle⟩ :=
    round_squares hs hM hH hL hMH hML hHL hMi hHi he hc hcomm ha hu haH haL hx c
  obtain ⟨_,_,_,hp⟩ := hy.2
  obtain ⟨l,ht,hl⟩ := hp.four_thirds hn r c cs cz ct
  exact ⟨l,ht,hl.trans (mul_le_mul_of_nonneg_left hle (by norm_num))⟩

#print axioms square_hull
#print axioms unequal_four_thirds

end
end FundamentalMatch
