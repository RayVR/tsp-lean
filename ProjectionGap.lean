import TripleDual
import UnitProjection

/-!
# A gap between projected triples and projected unit triples

Nine edges on seven vertices give a different minimum on the two convex sets.
A mixture of six tours attains the fractional minimum.
-/

namespace ProjectionGap
open Finset FractionalCuts CutObjectives TourCertificate TSPRealTours
noncomputable section

abbrev City := Fin 7

/-- The objective counts these nine undirected edges in three copies of the table. -/
def edges : Finset (City × City) :=
  {(0,1),(0,4),(1,2),(1,6),(2,3),(3,4),(3,5),(4,5),(5,6)}

def score (x : City → City → ℝ) : ℝ := ∑ e ∈ edges, 3 * x e.1 e.2

/-- Each bit position records a city in the triple.
The multiplicity equals two times the unordered weight. -/
def copies (a b c : City) : ℕ :=
  if a = b ∨ a = c ∨ b = c then 0 else
    match 2^a.val + 2^b.val + 2^c.val with
    | 35 | 69 | 38 | 42 | 50 | 88 => 1
    | 37 | 73 | 26 | 84 => 2
    | _ => 0

def tensor (a b c : City) : ℝ := (copies a b c : ℝ) / 6

private theorem swap_arms : ∀ a b c, copies a b c = copies a c b := by decide
private theorem swap_center : ∀ a b c, copies a b c = copies b a c := by decide
private theorem zero : ∀ a b, copies a b b = 0 := by decide
private theorem degree : ∀ v, ∑ a, ∑ b, copies v a b = 12 := by decide

set_option maxRecDepth 10000 in
private theorem sparse : ∀ S : Finset City, 2 ≤ S.card → S ≠ univ →
    (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, copies a b c) ≤ 12 * (S.card - 2) := by decide

theorem valid : TripleWeights tensor := by
  refine ⟨fun a b c => by unfold tensor; positivity,?_,?_,?_,?_,?_⟩
  · intro a b c
    unfold tensor
    rw [swap_arms]
  · intro a b c
    unfold tensor
    rw [swap_center]
  · intro a b
    simp [tensor,zero]
  · intro v
    simp only [used,tensor,← sum_div,← Nat.cast_sum,degree]
    norm_num
  intro S hs hp
  have h := Nat.cast_le (α := ℝ) |>.mpr (sparse S hs hp)
  rw [Nat.cast_mul,Nat.cast_sub hs] at h
  simp only [tripleMass,tensor,← sum_div,← Nat.cast_sum]
  simp only [Nat.cast_ofNat] at h
  linarith

private def price : City → ℕ := ![0,1,0,1,1,1,0]

private def region : Fin 4 → Finset City := ![{0,2,5},{0,3,6},{2,4,6},{1,3,4,5}]

private def cost (u v : City) : ℕ := ∑ e ∈ edges, 2 * edgeUse e.1 e.2 u v

private theorem bound : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    price a + price b + price c ≤ cost a b + cost a c + cost b c +
      ∑ i, if a ∈ region i ∧ b ∈ region i ∧ c ∈ region i then 1 else 0 := by
  decide

private theorem cost_eq {x : City → City → ℝ} (hx : ∀ i j, x i j = x j i) :
    3 * objective (fun i j => (cost i j : ℝ)) x = 2 * score x := by
  let c (e : City × City) := fun i j => (2:ℝ) * edgeInd e.1 e.2 i j
  have h : (fun i j => (cost i j : ℝ)) = fun i j => ∑ e ∈ edges, c e i j := by
    funext i j
    simp [cost,edgeUse,c,edgeInd]
  rw [h,objective_sum]
  simp only [c,objective_mul,objective_edge_value hx,score,← mul_sum]
  ring

/-- A dual certificate gives the lower bound for each feasible triple projection. -/
theorem lower {U : City → City → City → ℝ} (h : TripleWeights U) :
    7 / 2 ≤ score (used U) := by
  have hs : ∀ i, HalfCuts.large (region i) := by unfold HalfCuts.large; decide
  have hd := HalfCuts.triple_dual h cost price region (fun _ => 1) hs bound
  have hp : ∑ v, price v = 4 := by decide
  have hm : ∑ i, (region i).card = 13 := by decide
  rw [cost_eq h.symmetric,← Nat.cast_sum,hp] at hd
  simp only [Nat.cast_one,one_mul,sum_sub_distrib,← Nat.cast_sum,hm,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hd
  norm_num at hd
  linarith

theorem value : score (used tensor) = 7 / 2 := by
  have h : ∑ e ∈ edges, ∑ k, copies e.1 e.2 k = 7 := by decide
  simp only [score,used,tensor,← sum_div,← mul_sum,← Nat.cast_sum,h]
  norm_num

/-- Each feasible projection with integer entries after multiplication by three
has integer score. This condition also holds for all unit triples. -/
def thirdPoints : Set (City → City → ℝ) :=
  {x | (∃ U, TripleWeights U ∧ x = used U) ∧
    ∀ a b, ∃ m : ℕ, 3 * x a b = m}

theorem unit_mem (C : Finset (Finset City))
    (hs : ∀ T ∈ C, T.card = 3)
    (hv : ∀ v, (C.filter fun T => v ∈ T).card = 3)
    (hsparse : ∀ A : Finset City, 2 ≤ A.card → A ≠ univ →
      (C.filter fun T => T ⊆ A).card + 2 ≤ A.card) :
    unitProjection C ∈ thirdPoints := by
  refine ⟨unit_projection C hs hv hsparse,?_⟩
  intro i j
  by_cases h : i = j
  · exact ⟨0,by simp [unitProjection,h]⟩
  refine ⟨(C.filter fun T => i ∈ T ∧ j ∈ T).card,?_⟩
  rw [unitProjection,if_neg h]
  ring

theorem hull_bound {x : City → City → ℝ} (hx : x ∈ convexHull ℝ thirdPoints) :
    4 ≤ score x := by
  have hc : Convex ℝ {y | 4 ≤ score y} := by
    intro y hy z hz a b ha hb hsum
    change 4 ≤ score y at hy
    change 4 ≤ score z at hz
    change 4 ≤ score (a • y + b • z)
    have he : score (a • y + b • z) = a * score y + b * score z := by
      simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      ring
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hy ha,mul_le_mul_of_nonneg_left hz hb]
  have hsub : thirdPoints ⊆ {y | 4 ≤ score y} := by
    rintro y ⟨⟨U,hu,rfl⟩,h⟩
    choose m hm using h
    have he : score (used U) = ((∑ e ∈ edges, m e.1 e.2 : ℕ) : ℝ) := by
      simp only [score,hm,Nat.cast_sum]
    have hl := lower hu
    rw [he] at hl
    have hs : 7 ≤ 2 * (∑ e ∈ edges, m e.1 e.2) := by
      have hr : (7:ℝ) ≤ 2 * ((∑ e ∈ edges, m e.1 e.2 : ℕ) : ℝ) := by linarith
      exact_mod_cast hr
    change 4 ≤ score (used U)
    rw [he]
    exact_mod_cast (show 4 ≤ (∑ e ∈ edges, m e.1 e.2) by omega)
  exact convexHull_min hsub hc hx

theorem outside : used tensor ∉ convexHull ℝ thirdPoints := by
  intro h
  have hh := hull_bound h
  rw [value] at hh
  norm_num at hh

private def tours : Fin 6 → List City := ![
  [1,5,3,4,2,6], [2,4,6,3,1,5], [2,5,1,4,3,6],
  [2,6,3,4,1,5], [3,1,2,5,4,6], [3,1,4,6,2,5]]

private theorem counts : ∀ u v : City, ∑ k, copies u v k =
    ∑ i, pathEdgeCount u v 0 (tours i) 0 := by decide

/-- Six tours give the same table, with one sixth of the weight each. -/
theorem inside : used tensor ∈ convexHull ℝ (TourHull.points (0 : City)) := by
  refine mem_convexHull_of_scaled_tours (by decide) 0 6 (by decide) (fun _ => 1)
    tours (by unfold IsTour; decide) (by decide) ?_
  intro u v
  simp only [used,tensor,← sum_div,Nat.cast_ofNat,Nat.cast_one,one_mul,
    tourEdge_eq_count,← Nat.cast_sum,counts]
  ring

/-- Projection does not repair the failure of integral decomposition.
The point belongs to the tour polytope. -/
theorem strict_gap : TripleWeights tensor ∧
    used tensor ∉ convexHull ℝ thirdPoints ∧
    used tensor ∈ convexHull ℝ (TourHull.points (0 : City)) :=
  ⟨valid,outside,inside⟩

#print axioms unit_mem
#print axioms strict_gap

private def unitExample : Finset (Finset City) :=
  {{0,2,5},{0,3,6},{0,4,6},{1,2,5},{1,3,4},{1,3,5},{2,4,6}}

set_option maxRecDepth 10000 in
/-- The two bounds are sharp. A unit family attains the bound for the grid. -/
theorem sharp : IsLeast {z | ∃ U : City → City → City → ℝ, TripleWeights U ∧
      score (used U) = z} (7 / 2) ∧ IsLeast (score '' thirdPoints) 4 := by
  refine ⟨⟨⟨tensor,valid,value⟩,?_⟩,⟨⟨unitProjection unitExample,?_,?_⟩,?_⟩⟩
  · rintro z ⟨U,hu,rfl⟩
    exact lower hu
  · exact unit_mem unitExample (by decide) (by decide) (by decide)
  · have hn : ∀ e ∈ edges, e.1 ≠ e.2 := by decide
    have hc : ∑ e ∈ edges, (unitExample.filter fun T => e.1 ∈ T ∧ e.2 ∈ T).card = 4 := by
      decide
    calc
      _ = ∑ e ∈ edges, ((unitExample.filter fun T => e.1 ∈ T ∧ e.2 ∈ T).card : ℝ) := by
        refine sum_congr rfl fun e he => ?_
        rw [unitProjection,if_neg (hn e he)]
        ring
      _ = 4 := by rw [← Nat.cast_sum,hc]; norm_num
  rintro z ⟨x,hx,rfl⟩
  exact hull_bound (subset_convexHull ℝ _ hx)

#print axioms sharp

end
end ProjectionGap
