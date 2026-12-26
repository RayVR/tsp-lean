import PlaneDistance
import DigitTargets

/-!
# Four thirds on a set of collinear marks

The ambient graph consists of Euclidean unit pairs. Only marked
points on the line must be visited. The price of a step is the
shortest graph distance, so the other points can serve as transit
vertices. The set of shifts and the number of points for each mark
can grow arbitrarily slowly.
-/

namespace RailBridge.UnitPlane
open Finset
noncomputable section

open RailBridge.Digits RailBridge.Layers FractionalCuts TSPRealTours CutObjectives

variable {W : Type} {m : ℕ} [NeZero m]

/-- Distances count unit edges. Only the image of u consists of cities. -/
def price (S : Finset (ZMod m)) (u : W → ZMod m) (i j : W) : ℝ :=
  (graph S).dist (base (u i)) (base (u j))

theorem point_count (S : Finset (ZMod m)) (h : 0 ∈ S) :
    (points S).card ≤ m * S.card := by
  unfold points
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product,card_univ,ZMod.card]
  have hc := congrArg (m * ·) (card_erase_add_one h)
  dsimp only at hc
  rw [mul_add,mul_one,add_comm] at hc
  exact hc.le

/-- All marks are collinear. Unmarked points can lie on or above the line. -/
def PlaneTours (d : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], 3 ≤ Fintype.card W →
  ∀ (m : ℕ) [NeZero m] (S : Finset (ZMod m)), 0 ∈ S → S.card ≤ g (Fintype.card W) →
    (points S).card ≤ g (Fintype.card W) * Fintype.card W →
  ∀ (u : W → ZMod m), Function.Injective u →
    (∀ i j, (graph S).Reachable (base (u i)) (base (u j))) →
  ∀ (y : W → W → ℝ), SubtourFeasible y → (∀ i j, y i j = 0 ∨ y i j = 1 / (d : ℝ)) →
    (∃ z : W → Bool, ∀ i j, z i = z j → y i j = 0) →
    ∃ a l, IsTour a l ∧ pathCost (price S u) a l a ≤ 4/3 * objective (price S u) y

variable {d : ℕ} {g : ℕ → ℕ}

theorem plane_of_paths (H : PathTest (4/3) d) (hd : 0 < d) (g : ℕ → ℕ) :
    PlaneTours d g := by
  intro W _ _ hw m _ S _ _ _ u _ hr y hy hu hz
  obtain ⟨z,hz⟩ := hz
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let a := Classical.arbitrary W
  have ht := (uniform_iff_paths (by norm_num : (0 : ℝ) ≤ 4/3) hd).mpr H
  refine ⟨a,ht W hw a y hy hu z hz (price S u) ?_ ?_ ?_ ?_⟩
  · intro i j
    unfold price
    rw [SimpleGraph.dist_comm]
  · intro i
    simp [price,SimpleGraph.dist_self]
  · exact fun _ _ => Nat.cast_nonneg _
  intro i j k
  obtain ⟨p,hp⟩ := (hr i j).exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := (hr j k).exists_walk_length_eq_dist
  have h := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append,hp,hq] at h
  unfold price
  exact_mod_cast h

/-- A tour of the marks gives the exact inequality for cyclic shifts.
The factor two occurs on each side and cancels. -/
theorem PlaneTours.shift_bound (H : PlaneTours d g) : ShiftTest d (fun n => (g n).sqrt) := by
  intro t _
  refine ⟨t,0,le_rfl,?_⟩
  intro W _ _ L D u y h
  let S := shifts L D
  have h0 : 0 ∈ S := by
    unfold S
    rw [mem_shifts,length_iff]
    exact ⟨0,by simp [RailBridge.Digits.project],by simp⟩
  have hs : S.card ≤ (g (Fintype.card W)).sqrt := by
    rw [shifts_card h.side]
    exact h.steps
  have hv : (points S).card ≤ g (Fintype.card W) * Fintype.card W := by
    refine (point_count S h0).trans ?_
    rw [mul_comm _ S.card]
    refine (Nat.mul_le_mul hs h.sites).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.sqrt_le _)
  obtain ⟨a,l,hl,hcost⟩ := H W h.size _ S h0 (hs.trans (Nat.sqrt_le_self _)) hv
    u h.distinct (fun i j => (base_distance L D (u i) (u j)).1) y h.feasible h.uniform h.bipartite
  obtain ⟨h',σ,ha,hσ⟩ := tour_labels (price S u) hl h.multiple
  refine ⟨h',ShiftBound.of_perm σ ha ?_⟩
  have he : price S u = fun i j => 2 * (distance L D (u i) (u j) : ℝ) := by
    funext i j
    unfold price S
    rw [(base_distance L D (u i) (u j)).2,Nat.cast_mul,Nat.cast_ofNat]
  rw [← hσ,he,objective_mul,← mul_sum] at hcost
  linarith only [hcost]

theorem paths_iff_plane (hd : 0 < d) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    PathTest (4/3) d ↔ PlaneTours d g := by
  refine ⟨fun h => plane_of_paths h hd _,fun h =>
    (paths_iff_shifts hd (g := fun m => (g m).sqrt) ?_).mpr h.shift_bound⟩
  intro t
  obtain ⟨n,hn⟩ := hg (t*t)
  exact ⟨n,fun m hm => Nat.le_sqrt.mpr (hn m hm)⟩

#print axioms paths_iff_plane

end
end RailBridge.UnitPlane

namespace SymmetricLimits
open RailBridge.UnitPlane

variable {g : ℕ → ℕ}

/-- Only marked points on one line must appear in each tour.
Costs are shortest path lengths in the graph of unit pairs. -/
theorem half_integral_iff_plane (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    HalfIntegralBound ↔ PlaneTours 2 g :=
  half_integral_iff_paths.trans (paths_iff_plane (by decide) hg)

theorem four_thirds_iff_plane (b : ℕ) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → PlaneTours d g := by
  rw [four_thirds_iff_paths b]
  exact forall_congr' fun _ => forall_congr' fun _ => paths_iff_plane (by omega) hg

#print axioms four_thirds_iff_plane
#print axioms half_integral_iff_plane

end SymmetricLimits
