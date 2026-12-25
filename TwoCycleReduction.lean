import InsertionCuts
import RotationSupport
import DirectedProjection

/-!
# One triangle and one other odd cycle suffice for the half-integral bound

Choose any one positive path length. Each half-integral point is the
contraction of an extreme point of this form. Each symmetric cost with
zero diagonal has the same objective after the lift. A lifted metric
charges zero on every path step and on the inserted triangle.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

variable {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}

theorem TriangleAndCycle.size {R : Equiv.Perm (V × Bool)} (h : TriangleAndCycle R)
    (hl : 1 ≤ L) : 3 ≤ Fintype.card (City V L) := by
  obtain ⟨A,ha,_⟩ := h
  have hh := card_le_univ A
  rw [ha,Fintype.card_prod,Fintype.card_bool] at hh
  rw [Fintype.card_prod,Fintype.card_fin]
  exact hh.trans (Nat.mul_le_mul_left _ (by omega))

theorem TriangleAndCycle.extreme {R : Equiv.Perm (V × Bool)} (h : TriangleAndCycle R)
    (hl : 1 ≤ L) {a : City V L} {y : City V L → City V L → ℝ}
    (hy : SubtourFeasible y) (hv : Value a R y) :
    y ∈ Set.extremePoints ℝ {z | SubtourFeasible z} ∧
      ∀ i j, ∃ m : ℕ, (2 : ℝ) * y i j = m := by
  obtain ⟨he,hg⟩ := rail_extreme hl (h.size hl) h.odd hy hv
  refine ⟨he,fun i j => ?_⟩
  rcases hg i j with ht|ht|ht
  · exact ⟨0,by norm_num [ht]⟩
  · exact ⟨1,by norm_num [ht]⟩
  exact ⟨2,by norm_num [ht]⟩

open Insertion

/-- One rotation works at all positive lengths and for all costs.
There are two more paths than original cities. -/
theorem two_cycle_lift (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hd : ∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = m) :
    ∃ Q : Equiv.Perm ((V ⊕ Bool) × Bool), TriangleAndCycle Q ∧
      (∀ p, p.1 ≠ (Q p).1) ∧
      (∀ z : V ⊕ Bool → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p => z p.1 ≠ z (Q p).1).card) ∧
      ∀ L, 1 ≤ L → ∃ y : City (V ⊕ Bool) L → City (V ⊕ Bool) L → ℝ,
        SubtourFeasible y ∧ Value (.inl r,0) Q y ∧
        y ∈ Set.extremePoints ℝ {z | SubtourFeasible z} ∧
        (∀ i j, ∃ m : ℕ, (2 : ℝ) * y i j = m) ∧
        ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          objective (fun u v => c (fold r u.1) (fold r v.1)) y = objective c x := by
  letI : Nonempty V := ⟨r⟩
  obtain ⟨R,hR,hs,hv⟩ := half_support_single_rotation hx hd
  have htwo := two_cycles r R hs
  have hQ := loopless r hR
  have h4 := four_cut r hR (rotation_cut hx R hv)
  refine ⟨_,htwo,hQ,h4,fun L hl => ?_⟩
  obtain ⟨y,hy,hw⟩ := uniform_rail_point hl (.inl r,0) _ hQ h4
  obtain ⟨he,hh⟩ := htwo.extreme hl hy hw
  refine ⟨y,hy,hw,he,hh,fun c hsym hz => ?_⟩
  rw [hw _ (fun _ _ => hsym _ _),hv c hsym]
  simp only [rails,line_ofFn,hz,sum_const_zero,zero_add,portSum,portCity_rails,tip]
  rw [fold_sum r R (fun _ i j => c i j) (fun _ => hz)]

/-- For any ratio, only two fractional cycles are necessary. One is a
triangle. Fix the same path length everywhere. All path steps can be free. -/
theorem half_bound_iff_two_cycles (ρ : ℝ) (hl : 1 ≤ L) :
    (∀ (I : Type) [Fintype I] [DecidableEq I], 3 ≤ Fintype.card I →
      ∀ (r : I) (x : I → I → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = m) →
      ∀ c : I → I → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    (∀ (I : Type) [Fintype I] [DecidableEq I] (R : Equiv.Perm (I × Bool)),
      TriangleAndCycle R → (∀ p, p.1 ≠ (R p).1) →
      ∀ (a : City I L) (y : City I L → City I L → ℝ), Value a R y →
        y ∈ Set.extremePoints ℝ {z | SubtourFeasible z} →
      ∀ c : City I L → City I L → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        (∀ i (t : Fin L), c (i,t.castSucc) (i,t.succ) = 0) →
        ∃ l, IsTour a l ∧ pathCost c a l a ≤ ρ * objective c y) := by
  constructor
  · intro h I _ _ R htwo _ a y hv hy c hs hz hp ht _
    have hd := (htwo.extreme hl hy.1 hv).2
    exact h _ (htwo.size hl) a y hy.1 hd c hs hz hp ht
  intro h I _ _ _ r x hx hd c hs hz hp ht
  obtain ⟨R,hR,hq,_,hw⟩ := two_cycle_lift r hx hd
  obtain ⟨y,_,hv,hy,_,he⟩ := hw L hl
  let π (u : City (I ⊕ Bool) L) := fold r u.1
  have hπ : Function.Surjective π := fun i => ⟨(.inl i,0),rfl⟩
  obtain ⟨l,hlt,hlc⟩ := h _ R hR hq _ y hv hy (fun u v => c (π u) (π v))
    (fun _ _ => hs _ _) (fun _ => hz _) (fun _ _ => hp _ _)
    (fun _ _ _ => ht _ _ _) (fun _ _ => hz _)
  obtain ⟨z,hz',hle⟩ := DirectedProjection.exists_shortcut_tour π hπ c ht hlt
  rw [show objective (fun u v => c (π u) (π v)) y = _ from he c hs hz] at hlc
  exact ⟨z,hz',hle.trans hlc⟩

#print axioms two_cycle_lift
#print axioms half_bound_iff_two_cycles

end RailBridge.Subdivision
