import TwistSplits
import SpliceVertex

/-!
# A linear separation on integer metrics of diameter at most four

All copies share one vertex.
Distances between copies are sums of distances to that vertex.
-/

namespace TwistedPrism
open HalfCuts FractionalCuts TSPRealTours
noncomputable section

private theorem seed : SpliceBounds 3 cost (179/9) 20 :=
  ⟨metric.1,metric.2.2.1,⟨point,passes_half,point_cost⟩,
    ⟨0,route,tour,tour_price⟩,by
      intro W _ _ f hf z hz hd
      exact pull_bound f hf hz hd⟩

private theorem near (a b : Fin 18) : distance a b ≤ 2 := by
  by_cases h : a = b
  · simp [distance,h]
  rcases distance_range a b h with ha | ha <;> omega

private theorem metric_triangle (a b d : Fin 18) :
    distance a d ≤ distance a b + distance b d := by
  have h := metric.2.2.2 a b d
  unfold cost at h
  exact_mod_cast h

private theorem family (m : ℕ) (hm : 0 < m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (r : V) (d : V → V → ℕ),
      Fintype.card V = 17*m+1 ∧
      SpliceBounds 3 (fun a b => (d a b : ℝ)) (m*(179/9)) (m*20) ∧
      (∀ a b, a ≠ b → 1 ≤ d a b ∧ d a b ≤ 4) ∧ (∀ a, d a r ≤ 2) ∧
      (∀ a b v, d a v ≤ d a b + d b v) := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨Fin 18,inferInstance,inferInstance,0,distance,by decide,?_,?_,
      fun a => near a 0,metric_triangle⟩
    · simpa [cost] using seed
    intro a b hab
    rcases distance_range a b hab with h|h <;> omega
  | succ m hm ih =>
    obtain ⟨V,F,D,r,d,hcard,hd,hb,hr,ht⟩ := ih
    let A := {v : V // v ≠ r}
    let e := Equiv.optionSubtypeNe r
    let B := A ⊕ Fin 18
    let u : B → V := fun a => e (leftMap a)
    let v : B → Fin 18 := fun a => (rightMap a).getD 0
    let g (a b : B) := d (u a) (u b) + distance (v a) (v b)
    have he : Fintype.card (Option A) = Fintype.card V := Fintype.card_congr e
    have hn : 3 ≤ Fintype.card (Option A) := by omega
    have hc := (hd.relabel e).splice (seed.duplicate (by decide) 0) hn (by decide)
    have hs (a b : V) : d a b = d b a := by exact_mod_cast hd.symm a b
    have hzero (a : V) : d a a = 0 := by exact_mod_cast hd.diag a
    refine ⟨B,inferInstance,inferInstance,Sum.inr 0,g,?_,?_,?_,?_,?_⟩
    · rw [Fintype.card_option] at he
      simp only [B,Fintype.card_sum,Fintype.card_fin]
      omega
    · have heq : (fun a b => (g a b : ℝ)) =
          spliceCost (fun i j => (d (e i) (e j) : ℝ))
            (fun i j : Option (Fin 18) => cost (i.getD 0) (j.getD 0)) := by
        funext a b
        simp [spliceCost,cost,g,u,v]
      rw [heq]
      push_cast
      rw [add_mul,add_mul,one_mul,one_mul]
      exact hc
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have hne : a.val ≠ b.val := fun h => hab (congrArg Sum.inl (Subtype.ext h))
          simpa [g,u,v,e,leftMap,rightMap,distance] using hb _ _ hne
        | inr b =>
          change 1 ≤ d a.val r + distance 0 b ∧ d a.val r + distance 0 b ≤ 4
          have := (hb _ _ a.property).1
          have := hr a.val
          have := near 0 b
          omega
      | inr a =>
        cases b with
        | inl b =>
          change 1 ≤ d r b.val + distance a 0 ∧ d r b.val + distance a 0 ≤ 4
          rw [hs r b.val]
          have := (hb _ _ b.property).1
          have := hr b.val
          have := near a 0
          omega
        | inr b =>
          change 1 ≤ d r r + distance a b ∧ d r r + distance a b ≤ 4
          have hne : a ≠ b := fun h => hab (congrArg Sum.inr h)
          rcases distance_range a b hne with h|h <;> rw [hzero,h] <;> decide
    · intro a
      cases a with
      | inl a =>
        change d a.val r + distance 0 0 ≤ 2
        simpa [distance] using hr a.val
      | inr a =>
        change d r r + distance a 0 ≤ 2
        simpa [hzero] using near a 0
    intro a b w
    unfold g
    have := ht (u a) (u b) (u w)
    have := metric_triangle (v a) (v b) (v w)
    omega

/-- One ninth for each copy is a lower bound on the gap.
Thirds already prove the tour optimum. -/
theorem linear_gap (m : ℕ) (hm : 0 < m) :
    ∃ d : Fin (17*m+1) → Fin (17*m+1) → ℕ,
      (∀ a, d a a = 0) ∧ (∀ a b, a ≠ b → 1 ≤ d a b ∧ d a b ≤ 4) ∧
      (∀ a b, d a b = d b a) ∧ (∀ a b v, d a v ≤ d a b + d b v) ∧
      let c := fun a b => (d a b : ℝ)
      (∃ x, HalfCuts.Feasible x ∧ Domino.Feasible x ∧ CombFeasible 3 x ∧
        objective c x = m*(179/9) ∧ objective c x + m/9 = m*20) ∧
      IsLeast {s : ℝ | ∃ x, SubtourFeasible x ∧ Denominator 3 x ∧ objective c x = s} (m*20) ∧
      IsLeast {s : ℝ | ∃ x, FirstClosure x ∧ objective c x = s} (m*20) ∧
      IsLeast {s : ℝ | ∃ r l, IsTour r l ∧ pathCost c r l r = s} (m*20) := by
  obtain ⟨V,F,D,r,d,hcard,hd,hb,_,ht⟩ := family m hm
  let e := (Fintype.equivFinOfCardEq hcard).symm
  have h := hd.relabel e
  have hn : 3 ≤ Fintype.card (Fin (17*m+1)) := by rw [Fintype.card_fin]; omega
  obtain ⟨x,hx,hp⟩ := h.point
  have hd' := hx.domino hn
  refine ⟨fun a b => d (e a) (e b),fun a => ?_,fun a b hab => hb _ _ (e.injective.ne hab),
    fun a b => ?_,fun a b v => ht _ _ _,
    ⟨x,hx,hd',hd'.combs,hp,?_⟩,h.exact_values (by decide) hn⟩
  · exact_mod_cast hd.diag (e a)
  · exact_mod_cast hd.symm (e a) (e b)
  rw [hp]
  ring

#print axioms linear_gap
end
end TwistedPrism
