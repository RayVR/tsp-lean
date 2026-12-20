import DiamondSwitch

/-!
# Local changes on a set of vertices

A change preserves each other test that held before the change.
Each selected vertex with no free incident edge contributes one or more units if its test holds.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

open scoped Classical

theorem switches (S : Finset V) (c e : V → E) (T : V → Finset E)
    (hsep : ∀ v ∈ S, ∀ u ∈ S, v ≠ u →
      (¬ Disjoint (border g {v}) (border g {u}) ∧ c v ∈ border g {u}) ∨
        Disjoint (T v) (insert (e u) (insert (c u) (border g {u}))))
    (hstep : ∀ v ∈ S, ∀ X : Finset E, EvenState g X → Fires g (c v) (e v) v X →
      ∃ Y : Finset E, EvenState g Y ∧ (∀ i ∉ T v, i ∈ X ↔ i ∈ Y) ∧
        ∀ D : Finset E, pairExcess g D Y +
          (if Disjoint D (border g {v}) then 1 else 0) ≤ pairExcess g D X)
    (X : Finset E) (hx : EvenState g X) :
    ∃ Y : Finset E, EvenState g Y ∧ ∀ D : Finset E, pairExcess g D Y +
      (∑ v ∈ S, if Fires g (c v) (e v) v X then
        (if Disjoint D (border g {v}) then (1 : ℝ) else 0) else 0) ≤ pairExcess g D X := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    exact ⟨X, hx, fun D => by simp⟩
  | @insert v S hv ih =>
    have ih' := ih (fun a ha u hu => hsep a (mem_insert_of_mem ha) u (mem_insert_of_mem hu))
      (fun a ha => hstep a (mem_insert_of_mem ha))
    by_cases hfv : Fires g (c v) (e v) v X
    · obtain ⟨Y₁, hy₁, hfix, hdec⟩ := hstep v (mem_insert_self v S) X hx hfv
      have hkeep : ∀ u ∈ S, Fires g (c u) (e u) u X → Fires g (c u) (e u) u Y₁ := by
        intro u hu hfu
        rcases hsep v (mem_insert_self v S) u (mem_insert_of_mem hu) (fun h => hv (h ▸ hu)) with
          ⟨hb, hc⟩ | hd
        · exact (fires_exclusive hb hc hfv hfu).elim
        · exact (fires_stable (fun i hi => hfix i (disjoint_right.mp hd hi))).mp hfu
      obtain ⟨Y₂, hy₂, hY₂⟩ := ih' Y₁ hy₁
      refine ⟨Y₂, hy₂, fun D => ?_⟩
      rw [sum_insert hv, if_pos hfv]
      have hsum :
          (∑ u ∈ S, if Fires g (c u) (e u) u X then
            (if Disjoint D (border g {u}) then (1 : ℝ) else 0) else 0) ≤
          (∑ u ∈ S, if Fires g (c u) (e u) u Y₁ then
            (if Disjoint D (border g {u}) then (1 : ℝ) else 0) else 0) := by
        refine sum_le_sum fun u hu => ?_
        by_cases hfu : Fires g (c u) (e u) u X
        · simp [hfu, hkeep u hu hfu]
        · simp only [hfu, ↓reduceIte]
          split_ifs <;> norm_num
      linarith [hdec D, hY₂ D, hsum]
    · obtain ⟨Y, hy, hY⟩ := ih' X hx
      exact ⟨Y, hy, fun D => by simpa [sum_insert hv, hfv] using hY D⟩

end
end RailBridge.Uniform

/-!
# Sum of local color changes

Add the expected decreases for the vertices with no free incident edge.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

open scoped Classical

theorem switch_average (S : Finset V) (c e : V → E)
    (w : Finset E → ℝ) (hw : ∀ X, 0 ≤ w X)
    (he : ∀ X, w X ≠ 0 → EvenState g X)
    (hf : ∀ v ∈ S, mass w (Fires g (c v) (e v) v) = 1 / 16)
    (h : ∀ X : Finset E, EvenState g X → ∃ Y : Finset E, EvenState g Y ∧ ∀ D : Finset E, pairExcess g D Y +
      (∑ v ∈ S, if Fires g (c v) (e v) v X then
        (if Disjoint D (border g {v}) then (1 : ℝ) else 0) else 0) ≤ pairExcess g D X) :
    ∃ Y : Finset E → Finset E, (∀ X, EvenState g (Y X)) ∧
      ∀ D : Finset E, ∑ X, w X * pairExcess g D (Y X) +
          ((S.filter fun v => Disjoint D (border g {v})).card : ℝ) / 16
        ≤ ∑ X, w X * pairExcess g D X := by
  let Y : Finset E → Finset E := fun X =>
    if hx : w X ≠ 0 then (h X (he X hx)).choose else ∅
  refine ⟨Y, ?_, ?_⟩
  · intro X
    dsimp only [Y]
    split_ifs with hx
    · exact (h X (he X hx)).choose_spec.1
    · intro f
      simp
  · intro D
    have hpt : ∀ X : Finset E,
        w X * pairExcess g D (Y X) +
          w X * ∑ v ∈ S, (if Fires g (c v) (e v) v X then
            (if Disjoint D (border g {v}) then (1 : ℝ) else 0) else 0) ≤
          w X * pairExcess g D X := by
      intro X
      by_cases hx : w X ≠ 0
      · rw [show Y X = (h X (he X hx)).choose from dif_pos hx, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((h X (he X hx)).choose_spec.2 D) (hw X)
      · push_neg at hx
        simp [hx]
    have hsum := sum_le_sum fun X (_ : X ∈ univ) => hpt X
    rw [sum_add_distrib] at hsum
    have hgain : (∑ X : Finset E, w X * ∑ v ∈ S, (if Fires g (c v) (e v) v X then
          (if Disjoint D (border g {v}) then (1 : ℝ) else 0) else 0)) =
        ((S.filter fun v => Disjoint D (border g {v})).card : ℝ) / 16 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      have hterm : ∀ v ∈ S,
          (∑ X : Finset E, w X * (if Fires g (c v) (e v) v X then
            (if Disjoint D (border g {v}) then (1 : ℝ) else 0) else 0)) =
          if Disjoint D (border g {v}) then (1 : ℝ) / 16 else 0 := by
        intro v hv
        split_ifs with hd
        · rw [← hf v hv, mass]
          refine sum_congr rfl fun X _ => ?_
          split_ifs <;> ring
        · simp
      rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul]
      ring
    rwa [hgain] at hsum

end
end RailBridge.Uniform

/-!
# A distribution that improves the uniform distribution

A selected vertex lies on two triangles with a common edge.
If two tests can hold together, each change must preserve the other test.
No choice depends on the free edge set.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

theorem diamond_law [Nonempty V] (hj : Joins g univ univ) (hEv : EvenState g univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card) (hn : 4 ≤ Fintype.card V)
    (S : Finset V) (c e : V → E) (T : V → Finset E)
    (hwit : ∀ v ∈ S, ∃ (u z t : V) (a b d : E), T v = {a,b,c v} ∧
      (g a = (v,u) ∨ g a = (u,v)) ∧ (g b = (v,z) ∨ g b = (z,v)) ∧
      (g (c v) = (u,z) ∨ g (c v) = (z,u)) ∧ (g d = (v,t) ∨ g d = (t,v)) ∧
      (g (e v) = (u,t) ∨ g (e v) = (t,u)) ∧
      v ≠ u ∧ v ≠ z ∧ v ≠ t ∧ u ≠ z ∧ u ≠ t ∧ z ≠ t)
    (hsep : ∀ v ∈ S, ∀ u ∈ S, v ≠ u →
      (¬ Disjoint (border g {v}) (border g {u}) ∧ c v ∈ border g {u}) ∨
        Disjoint (T v) (insert (e u) (insert (c u) (border g {u})))) :
    ∃ Y : Finset E → Finset E, (∀ X, EvenState g (Y X)) ∧
      ∀ D : Finset E, (∑ X, cycleWeight g X * pairExcess g D (Y X)) +
        ((S.filter fun v => Disjoint D (border g {v})).card : ℝ) / 16 ≤
        ∑ X, cycleWeight g X * pairExcess g D X := by
  classical
  refine switch_average S c e _ (cycle_law hj).1 (fun _ h => weight_even h) ?_
    (switches S c e T hsep ?_)
  · intro v hv
    obtain ⟨u,z,t,a,b,d,_,_,_,hc,_,he,hvu,hvz,hvt,huz,hut,hzt⟩ := hwit v hv
    exact fires_mass hj hEv h4 h6 hn hc he hvu hvz hvt huz hut hzt
  · intro v hv X hx ht
    obtain ⟨u,z,t,a,b,d,hT,ha,hb,hc,hd,he,hvu,hvz,hvt,huz,hut,hzt⟩ := hwit v hv
    rw [hT]
    exact guarded_change hEv ha hb hc hd he hvu hvz hvt huz hut hzt X hx ht

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.switches
#print axioms RailBridge.Uniform.diamond_law
