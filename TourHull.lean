import TourMoments
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology

namespace TourHull
open Finset FractionalCuts LiftedSubtour TSPRealTours TourMoments
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The symmetric zero-one edge tables of tours with anchor `r`.
The objective identity tests each edge by a symmetric unit cost. -/
def points (r : V) : Set (V → V → ℝ) :=
  {x | SubtourFeasible x ∧ (∀ u v, x u v = 0 ∨ x u v = 1) ∧
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = pathCost c r l r}

theorem points_finite (r : V) : (points r).Finite := by
  have h : {x : V → V → ℝ | ∀ u v, x u v ∈ ({0,1} : Set ℝ)}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.toFinite _
  refine h.subset fun x hx u v => ?_
  simpa using hx.2.1 u v

theorem mem_of_tour (hn : 3 ≤ Fintype.card V) {r : V} {l : List V} (ht : IsTour r l) :
    ∃ x ∈ points r, ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = pathCost c r l r := by
  obtain ⟨x,h01,hm,_,ho⟩ := exists_signed_tour_point hn ht
  have he : (fun u v => moment x {(u,v)}) = x := by
    funext u v
    simpa only [insert_empty_eq,moment_empty,one_mul] using moment_insert_one h01 ∅ u v
  have hfe := (hm 0).projection
  rw [he] at hfe
  exact ⟨x,⟨hfe,h01,l,ht,ho⟩,ho⟩

/-- A linear functional on symmetric edge tables is a symmetric cost objective. -/
theorem cost_of_linear (f : (V → V → ℝ) →L[ℝ] ℝ) :
    ∃ c : V → V → ℝ, (∀ u v, c u v = c v u) ∧
      ∀ x : V → V → ℝ, (∀ u v, x u v = x v u) → objective c x = f x := by
  let e := fun u v i j : V => if u = i ∧ v = j then (1 : ℝ) else 0
  let a := fun u v => f (e u v)
  refine ⟨fun u v => a u v + a v u,fun _ _ => add_comm _ _,?_⟩
  intro x hx
  have he : (∑ u, ∑ v, x u v • e u v) = x := by
    ext i j
    simp [sum_apply,e,ite_and]
  have fe : (∑ u, ∑ v, a u v * x u v) = f x := by
    conv => rhs; rw [← he]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have fs : (∑ u, ∑ v, a v u * x u v) = f x := by
    rw [sum_comm,← fe]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hx v u]
  simp only [objective,add_mul,sum_add_distrib,fe,fs]
  ring

/-- A symmetric point belongs to the tour polytope if each symmetric objective
has a tour with cost at most the point's value. -/
theorem mem_convexHull (hn : 3 ≤ Fintype.card V) (r : V) {x : V → V → ℝ}
    (hx : ∀ u v, x u v = x v u)
    (h : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ objective c x) :
    x ∈ convexHull ℝ (points r) := by
  by_contra hnot
  obtain ⟨f,b,hb,hsep⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
    (points_finite r).isCompact_convexHull.isClosed hnot
  obtain ⟨c,hc,hf⟩ := cost_of_linear f
  obtain ⟨l,ht,hcost⟩ := h c hc
  obtain ⟨y,hy,ho⟩ := mem_of_tour hn ht
  rw [← ho c hc,hf y hy.1.symm,hf x hx] at hcost
  exact not_le_of_gt (hb.trans (hsep y (subset_convexHull ℝ _ hy))) hcost

/-- The table gives weight two to each nonempty proper cut in the family. -/
def Tight (F : Finset (Finset V)) (x : V → V → ℝ) : Prop :=
  ∀ A ∈ F, A.Nonempty → A ≠ univ → cutWeight x A = 2

private theorem cut_combo (x y : V → V → ℝ) (a b : ℝ) (A : Finset V) :
    cutWeight (a • x + b • y) A = a * cutWeight x A + b * cutWeight y A := by
  simp only [cutWeight,crossWeight,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    sum_add_distrib,mul_sum]

theorem Tight.combine {x y : V → V → ℝ} {F : Finset (Finset V)}
    (hx : Tight F x) (hy : Tight F y) {a b : ℝ} (hab : a + b = 1) :
    Tight F (a • x + b • y) := by
  intro A hA hn hp
  rw [cut_combo,hx A hA hn hp,hy A hA hn hp,← add_mul,hab,one_mul]

/-- On a face with tight cuts, a convex combination needs only tours
that satisfy all the cut equalities. -/
theorem restrict_cuts (r : V) {x : V → V → ℝ} {F : Finset (Finset V)}
    (hx : x ∈ convexHull ℝ (points r)) (ht : Tight F x) :
    x ∈ convexHull ℝ {y ∈ points r | Tight F y} := by
  let H := convexHull ℝ {y ∈ points r | Tight F y}
  let lower := fun y : V → V → ℝ =>
    ∀ A ∈ F, A.Nonempty → A ≠ univ → 2 ≤ cutWeight y A
  let K := {y | lower y ∧ (Tight F y → y ∈ H)}
  have hsub : points r ⊆ K := fun _ hy =>
    ⟨fun A _ hn hp => hy.1.subtour A hn hp,fun h => subset_convexHull ℝ _ ⟨hy,h⟩⟩
  have hconv : Convex ℝ K := by
    intro y hy z hz a b ha hb hab
    have hsum : ∀ A ∈ F, A.Nonempty → A ≠ univ →
        0 ≤ a * (cutWeight y A - 2) ∧ 0 ≤ b * (cutWeight z A - 2) := by
      intro A hA hn hp
      exact ⟨mul_nonneg ha (sub_nonneg.mpr (hy.1 _ hA hn hp)),
        mul_nonneg hb (sub_nonneg.mpr (hz.1 _ hA hn hp))⟩
    constructor
    · intro A hA hn hp
      rw [cut_combo]
      obtain ⟨hl,hr⟩ := hsum A hA hn hp
      linarith
    intro he
    rcases ha.eq_or_lt with rfl|ha
    · rw [zero_add] at hab
      subst b
      simpa only [zero_smul,zero_add,one_smul] using
        (hz.2 (by simpa only [zero_smul,zero_add,one_smul] using he))
    rcases hb.eq_or_lt with rfl|hb
    · rw [add_zero] at hab
      subst a
      simpa only [zero_smul,add_zero,one_smul] using
        (hy.2 (by simpa only [zero_smul,add_zero,one_smul] using he))
    have hboth : ∀ A ∈ F, A.Nonempty → A ≠ univ →
        cutWeight y A = 2 ∧ cutWeight z A = 2 := by
      intro A hA hn hp
      obtain ⟨hl,hr⟩ := hsum A hA hn hp
      have ht' := he A hA hn hp
      rw [cut_combo] at ht'
      have hy0 : a * (cutWeight y A - 2) = 0 := by linarith
      have hz0 : b * (cutWeight z A - 2) = 0 := by linarith
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left ha.ne'),
        sub_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left hb.ne')⟩
    exact convex_convexHull ℝ _ (hy.2 fun A hA hn hp => (hboth A hA hn hp).1)
      (hz.2 fun A hA hn hp => (hboth A hA hn hp).2) ha.le hb.le hab
  exact (convexHull_min hsub hconv hx).2 ht

#print axioms restrict_cuts
#print axioms cost_of_linear
#print axioms mem_convexHull
end TourHull
