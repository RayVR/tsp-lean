import DirectedProjection
import MatchingMasses
import SubdivisionPoint

/-!
# Fixed tours for all metrics

The tours and their real weights are independent of the metric.
Positive distances suffice to test the bound.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

open FractionalCuts TSPRealTours

variable {J : Type} [Fintype J]

def Fixed {V : Type} [Fintype V] (r : V) (x : V → V → ℝ) (l : J → List V) (w : J → ℝ) : Prop :=
  (∀ j, IsTour r (l j)) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
  ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) → (∀ a, c a a = 0) →
    (∀ a b d, c a d ≤ c a b + c b d) →
    (∑ j, w j * pathCost c r (l j) r) ≤ 4 / 3 * objective c x

theorem fixed_of_positive {V : Type} [Fintype V] [DecidableEq V]
    {r : V} {x : V → V → ℝ} {l : J → List V} {w : J → ℝ}
    (ht : ∀ j, IsTour r (l j)) (hw : ∀ j, 0 ≤ w j) (hw1 : (∑ j, w j) = 1)
    (h : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) → (∀ a, c a a = 0) →
      (∀ a b d, c a d ≤ c a b + c b d) → (∀ a b, a ≠ b → 0 < c a b) →
      (∑ j, w j * pathCost c r (l j) r) ≤ 4 / 3 * objective c x) :
    Fixed r x l w := by
  refine ⟨ht, hw, hw1, ?_⟩
  intro c hc hz htri
  let d := fun a b : V => if a = b then (0 : ℝ) else 1
  have hd (a b) : 0 ≤ d a b := by unfold d; split <;> norm_num
  have htest (t : ℝ) (hp : 0 < t) :
      (∑ j, w j * pathCost c r (l j) r) ≤ 4 / 3 * (objective c x + t * objective d x) := by
    let f := fun a b => c a b + t * d a b
    have hf (a b) : f a b = f b a := by simp [f, d, hc a b, eq_comm]
    have hz' (a) : f a a = 0 := by simp [f, d, hz]
    have ht' (a b e) : f a e ≤ f a b + f b e := by
      have hd' : d a e ≤ d a b + d b e := by
        unfold d
        split_ifs <;> norm_num
        simp_all
      unfold f
      linarith only [htri a b e, mul_le_mul_of_nonneg_left hd' hp.le]
    have hpos (a b) (ha : a ≠ b) : 0 < f a b := by
      have he := htri a b a
      rw [hz, hc b a] at he
      simp only [f, d, if_neg ha, mul_one]
      linarith
    have he := h f hf hz' ht' hpos
    unfold f at he
    rw [CutObjectives.objective_add, CutObjectives.objective_mul] at he
    refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (pathCost_mono c f (fun a b => le_add_of_nonneg_right (mul_nonneg hp.le (hd a b))) r (l j) r)
      (hw j)) he
  apply le_of_not_gt
  intro hn
  let gap := (∑ j, w j * pathCost c r (l j) r) - 4 / 3 * objective c x
  have hg : 0 < gap := sub_pos.mpr hn
  let t := gap / (2 * |objective d x| + 1)
  have hp : 0 < 2 * |objective d x| + 1 := by positivity
  have ht : 0 < t := div_pos hg hp
  have he : t * (2 * |objective d x| + 1) = gap := div_mul_cancel₀ _ hp.ne'
  have hb := htest t ht
  unfold gap at he
  linarith only [hb, he, ht, mul_le_mul_of_nonneg_left (le_abs_self (objective d x)) ht.le,
    mul_nonneg ht.le (abs_nonneg (objective d x))]

/-- A projection to the subdivided edges of a cubic graph.
The test costs are zero on the three edges of each triangle. -/
def RailProjection {V : Type} [Fintype V] (n : ℕ)
    (R : Equiv.Perm (I × Bool)) (x : V → V → ℝ) : Prop :=
  ∃ π : V → City I n, Function.Surjective π ∧
    ∀ (b : I → ℝ) (c : City I n → City I n → ℝ),
      (∀ v z, c v z = c z v) → (∀ v, c v v = 0) →
      (∀ u v z, c u z ≤ c u v + c v z) →
      (∀ p, c (tip n p) (tip n (R p)) = 0) →
      (∀ i (s : Fin n), c (i, s.castSucc) (i, s.succ) ≤ b i) →
      objective (fun u v => c (π u) (π v)) x ≤ ∑ i, (n : ℝ) * b i

omit [DecidableEq I] in
theorem Value.projection {R : Equiv.Perm (I × Bool)}
    {r : City I n} {x : City I n → City I n → ℝ} (hv : Value r R x) :
    RailProjection n R x :=
  ⟨id, Function.surjective_id, fun b c hc _ _ => hv.le b c hc⟩

variable {R : Equiv.Perm (I × Bool)}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (hs : Simple R)

include hR h4 htri hs in
theorem Fixed.matchings {V : Type} [Fintype V] {r : V} {x : V → V → ℝ}
    {l : J → List V} {w : J → ℝ} (hf : Fixed r x l w)
    (hv : RailProjection n R x) (hn : 8 * Fintype.card I + 4 ≤ n) :
    ∃ D : J → Finset I, (∀ j, Matching R (D j)) ∧ ∀ i,
      3 * ((n : ℝ) - 2) * (∑ j, w j * if i ∈ D j then 1 else 0) ≤ n + 8 * Fintype.card I := by
  obtain ⟨π, hp, hv⟩ := hv
  let m := fun j => DirectedProjection.projectedTour π r (l j)
  have hm (j) : IsTour (π r) (m j) := DirectedProjection.projectedTour_isTour π hp (hf.1 j)
  refine matching_masses hR h4 htri hs hn m hm w hf.2.1 hf.2.2.1 ?_
  intro i c hc hz ht ha hb
  let d := fun u v => c (π u) (π v)
  have h := hf.2.2.2 d (fun _ _ => hc _ _) (fun _ => hz _) (fun _ _ _ => ht _ _ _)
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (hv _ _ hc hz ht ha hb) (by norm_num)))
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (DirectedProjection.projectedTour_cost π c ht _ _) (hf.2.1 j)

#print axioms Fixed.matchings
#print axioms fixed_of_positive

end
end RailBridge.Subdivision
