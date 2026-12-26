import AffineTours
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Mean distances on affine maps

Use all translations of the common input. The linear response at each
city stays constant. The cost of each step becomes its mean distance.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open TSPRealTours
open scoped BigOperators
variable {I J V : Type} [Fintype I] [DecidableEq I]
    {X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)} {L : AddGroupSeminorm (J → 𝔽)}

/-- The distance between two maps uses the same uniform input for each map. -/
def distance (L : AddGroupSeminorm (J → 𝔽)) (X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽))
    (u v : V) : ℝ :=
  𝔼 t, L (X u t + X v t)

theorem distance_symm (L : AddGroupSeminorm (J → 𝔽)) (X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽))
    (u v) : distance L X u v = distance L X v u :=
  expect_congr rfl fun t _ => by rw [add_comm]

theorem distance_self (L : AddGroupSeminorm (J → 𝔽)) (X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽))
    (u) : distance L X u u = 0 := by
  simp [distance,twice]

theorem distance_nonneg (L : AddGroupSeminorm (J → 𝔽)) (X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽))
    (u v) : 0 ≤ distance L X u v := expect_nonneg fun _ _ => apply_nonneg _ _

theorem distance_triangle (L : AddGroupSeminorm (J → 𝔽)) (X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽))
    (u v w) : distance L X u w ≤ distance L X u v + distance L X v w := by
  unfold distance
  rw [← expect_add_distrib]
  refine expect_le_expect fun t _ => ?_
  have ht := map_add_le_add L (X u t + X v t) (X v t + X w t)
  rwa [add_assoc,← add_assoc (X v t),twice,zero_add] at ht

theorem Short.mean {c : V → V → ℝ} (h : Short c L X) (u v) : distance L X u v ≤ c u v :=
  expect_le univ_nonempty fun t _ => h u v t

private def copies (L : AddGroupSeminorm (J → 𝔽)) (I : Type) [Fintype I] [DecidableEq I] :
    AddGroupSeminorm ((I → 𝔽) × J → 𝔽) where
  toFun y := 𝔼 t, L (fun j => y (t,j))
  map_zero' := by
    change (𝔼 _t : I → 𝔽, L 0) = 0
    simp
  add_le' := by
    intro x y
    rw [← expect_add_distrib]
    exact expect_le_expect fun t _ => map_add_le_add L (fun j => x (t,j)) (fun j => y (t,j))
  neg' := by
    intro x
    exact expect_congr rfl fun t _ => map_neg_eq_map L (fun j => x (t,j))

private def translates (X : (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)) :
    (I → 𝔽) →ᵃ[𝔽] ((I → 𝔽) × J → 𝔽) where
  toFun a e := X (a + e.1) e.2
  linear :=
    { toFun := fun a e => X.linear a e.2
      map_add' := by intro a b; funext e; simp
      map_smul' := by intro k a; funext e; simp }
  map_vadd' := by
    intro b a
    funext e
    change X (a + b + e.1) e.2 = X.linear a e.2 + X (b + e.1) e.2
    rw [add_assoc,shift,Pi.add_apply]

/-- The cost bound needs only the mean distance. Individual inputs can cost more. -/
theorem mean_tour [Fintype V] {d : V → I → 𝔽} (hd : ∑ v, d v = 0)
    (L : AddGroupSeminorm (J → 𝔽)) (X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽))
    {r : V} {l : List V} (hl : IsTour r l) :
    L (∑ v, (X v).linear (d v)) ≤ pathCost (distance L X) r l r := by
  have h : Short (distance L X) (copies L I) (fun v => translates (X v)) := by
    intro u v a
    change (𝔼 t, L (X u (a + t) + X v (a + t))) ≤ 𝔼 t, L (X u t + X v t)
    apply le_of_eq
    exact Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  have hh := h.tour hd hl
  let Y := ∑ v, (translates (X v)).linear (d v)
  have he (t : I → 𝔽) : (fun j => Y (t,j)) = ∑ v, (X v).linear (d v) := by
    funext j
    simp only [Y,sum_apply]
    rfl
  change (𝔼 t, L (fun j => Y (t,j))) ≤ _ at hh
  simpa only [he,Fintype.expect_const] using hh

#print axioms mean_tour

end
end RailBridge.Transport
