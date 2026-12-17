import DirectedSystems
import LayerCycle

/-!
# Directed Sherali-Adams Lift

Layered cycle assignments give directed Sherali-Adams moments when each sparse event satisfies
the required cut inequality.
-/

namespace DirectedGap

open Finset LiteralLifting SubtourSquares

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]
variable {L t : ℕ} [NeZero L]

private def event (σ π : Equiv.Perm E) (U : Finset ((E × Fin L) × (E × Fin L)))
    (N : List ((E × Fin L) × (E × Fin L))) (S : Finset (Fin L)) : ℝ :=
  eval (pointMoments (hit (V := E × Fin L) (layered (E := E) (L := L) σ π S))) U N

private theorem event_eq (σ π : Equiv.Perm E)
    (U : Finset ((E × Fin L) × (E × Fin L)))
    (N : List ((E × Fin L) × (E × Fin L))) (S : Finset (Fin L)) :
    event σ π U N S =
      pointMoments (hit (V := E × Fin L) (layered (E := E) (L := L) σ π S)) U *
        (N.map fun e => 1 - hit (V := E × Fin L)
          (layered (E := E) (L := L) σ π S) e.1 e.2).prod := by
  induction N generalizing U with
  | nil => simp [event, eval]
  | cons e N ih =>
      change event σ π U N S - event σ π (insert e U) N S = _
      rw [ih, ih, hit_insert (V := E × Fin L)]
      simp only [List.map_cons, List.prod_cons]
      ring

private def sourceLayers
    (U : Finset ((E × Fin L) × (E × Fin L)))
    (N : List ((E × Fin L) × (E × Fin L))) : Finset (Fin L) :=
  U.image (fun e => e.1.2) ∪ N.toFinset.image (fun e => e.1.2)

omit [Fintype E] [NeZero L] in
private theorem sourceLayers_card_le
    (U : Finset ((E × Fin L) × (E × Fin L)))
    (N : List ((E × Fin L) × (E × Fin L))) :
    (sourceLayers U N).card ≤ U.card + N.length := by
  unfold sourceLayers
  calc
    _ ≤ (U.image fun e => e.1.2).card + (N.toFinset.image fun e => e.1.2).card :=
      card_union_le _ _
    _ ≤ U.card + N.toFinset.card := add_le_add (card_image_le) (card_image_le)
    _ ≤ U.card + N.length := Nat.add_le_add_left N.toFinset_card_le _

omit [Fintype E] [DecidableEq E] in
private theorem layered_singleton_eq_empty (σ π : Equiv.Perm E)
    (j : Fin L) (v : E × Fin L) (hv : v.2 ≠ j) :
    layered (E := E) (L := L) σ π {j} v =
      layered (E := E) (L := L) σ π (∅ : Finset (Fin L)) v := by
  simp [layered, hv]

private theorem event_singleton_eq_empty (σ π : Equiv.Perm E)
    (U : Finset ((E × Fin L) × (E × Fin L)))
    (N : List ((E × Fin L) × (E × Fin L))) {j : Fin L}
    (hj : j ∉ sourceLayers U N) : event σ π U N {j} = event σ π U N ∅ := by
  have hU (e : (E × Fin L) × (E × Fin L)) (he : e ∈ U) : e.1.2 ≠ j := by
    intro h
    apply hj
    apply mem_union_left
    exact mem_image.mpr ⟨e,he,h⟩
  have hN (e : (E × Fin L) × (E × Fin L)) (he : e ∈ N) : e.1.2 ≠ j := by
    intro h
    apply hj
    apply mem_union_right
    exact mem_image.mpr ⟨e,List.mem_toFinset.mpr he,h⟩
  rw [event_eq, event_eq]
  congr 1
  · unfold pointMoments
    apply Finset.prod_congr rfl
    intro e he
    unfold hit
    rw [layered_singleton_eq_empty σ π j e.1 (hU e he)]
  · apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    unfold hit
    rw [layered_singleton_eq_empty σ π j e.1 (hN e he)]

/-- Layered cycle moments satisfy the directed Sherali-Adams system. -/
theorem layered_directedSA (hL : 2 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ)
    (hnorm : μ 1 = 1)
    (hpos : ∀ f : Finset (Fin L) → ℝ, (∀ S, 0 ≤ f S) → 0 ≤ μ f)
    (hcut : ∀ (x : E × Fin L → Bool), (∃ u v, x u ≠ x v) →
      ∀ f : Finset (Fin L) → ℝ, (∀ S, 0 ≤ f S) →
      (∃ U : Finset (Fin L), U.card ≤ t ∧ ∀ j ∉ U, f {j} = f ∅) →
      0 ≤ μ (fun S => f S *
        (outMass x (hit (V := E × Fin L) (layered σ π S)) - 1))) :
    DirectedSA t (arcMoment (fun S => layered σ π S) μ (t+1)) := by
  let m := arcMoment (fun S => layered σ π S) μ (t+1)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [m]
    unfold arcMoment
    simp only [card_empty, zero_le, ↓reduceIte, pointMoments, prod_const_one,
      LinearMap.coe_mk, AddHom.coe_mk]
    change μ 1 = 1
    exact hnorm
  · intro U hU
    dsimp only [m]
    unfold arcMoment
    rw [if_neg (by omega)]
  · intro U N hbudget
    let q : ℝ := eval m U N
    let x : (E × Fin L) → (E × Fin L) → ℝ :=
      fun u v => eval m (insert (u,v) U) N
    let f : Finset (Fin L) → ℝ := event σ π U N
    have hq : q = μ f := by
      exact eval_arcMoment (fun S => layered σ π S) μ
        (hdeg := show U.card + N.length ≤ t + 1 by omega)
    have hx (u v : E × Fin L) : x u v = μ (fun S => f S *
        hit (V := E × Fin L) (layered σ π S) u v) := by
      have hc := card_insert_le (u,v) U
      unfold x m
      rw [eval_arcMoment _ _ (by omega)]
      apply congr_arg μ
      funext S
      rw [eval_hit_insert, mul_comm]
      rfl
    have hf0 : ∀ S, 0 ≤ f S := fun S => eval_hit_nonneg (layered σ π S) U N
    have hfsparse : ∃ A : Finset (Fin L), A.card ≤ t ∧ ∀ j ∉ A, f {j} = f ∅ := by
      refine ⟨sourceLayers U N, (sourceLayers_card_le U N).trans hbudget, ?_⟩
      intro j hj
      exact event_singleton_eq_empty σ π U N hj
    have hrow (u : E × Fin L) : ∑ v, x u v = q := by
      simp_rw [hx]
      rw [← map_sum]
      rw [hq]
      congr 1
      funext S
      rw [Finset.sum_apply, ← Finset.mul_sum, hit_out]
      ring
    have hcol (v : E × Fin L) : ∑ u, x u v = q := by
      simp_rw [hx]
      rw [← map_sum]
      rw [hq]
      congr 1
      funext S
      rw [Finset.sum_apply, ← Finset.mul_sum,
        hit_in _ (layered_bijective σ π S)]
      ring
    refine ⟨?_, hrow, hcol⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ q
      rw [hq]
      exact hpos f hf0
    · intro u v
      change 0 ≤ x u v ∧ x u v ≤ q
      rw [hx]
      constructor
      · apply hpos
        intro S
        exact mul_nonneg (hf0 S) (by unfold hit; split_ifs <;> norm_num)
      · have hnonneg := hpos (fun S => f S *
            (1 - hit (V := E × Fin L) (layered σ π S) u v)) (fun S => by
          apply mul_nonneg (hf0 S)
          unfold hit
          split_ifs <;> norm_num)
        have heq : (fun S => f S *
            (1 - hit (V := E × Fin L) (layered σ π S) u v)) =
            f - fun S => f S * hit (V := E × Fin L) (layered σ π S) u v := by
          funext S
          change f S * (1 - hit (layered σ π S) u v) =
            f S - f S * hit (layered σ π S) u v
          ring
        rw [heq, μ.map_sub, ← hq, ← hx] at hnonneg
        rw [← hx]
        exact sub_nonneg.mp hnonneg
    · intro u
      change x u u = 0
      rw [hx]
      have hz : (fun S => f S *
          hit (V := E × Fin L) (layered σ π S) u u) = 0 := by
        funext S
        simp [hit, layered_ne_self hL σ π S u]
      rw [hz, map_zero]
    · intro u
      change (∑ v, x u v) = ∑ v, x v u
      rw [hrow, hcol]
    · intro s hs
      have hc := hcut s hs f hf0 hfsparse
      have hout : outMass s x = μ (fun S => f S * outMass s
          (hit (V := E × Fin L) (layered σ π S))) := by
        rw [show x = fun u v => μ (fun S => f S *
          hit (V := E × Fin L) (layered σ π S) u v) from funext fun u => funext fun v => hx u v]
        exact outMass_linear (fun S => layered σ π S) μ f s
      have heq : (fun S => f S *
          (outMass s (hit (V := E × Fin L) (layered σ π S)) - 1)) =
          (fun S => f S * outMass s
            (hit (V := E × Fin L) (layered σ π S))) - f := by
        funext S
        change f S * (outMass s (hit (layered σ π S)) - 1) =
          f S * outMass s (hit (layered σ π S)) - f S
        ring
      rw [heq, μ.map_sub, ← hout, ← hq] at hc
      exact sub_nonneg.mp hc
    · intro s hs
      let s' : E × Fin L → Bool := fun u => !s u
      have hs' : ∃ u v, s' u ≠ s' v := by
        obtain ⟨u,v,huv⟩ := hs
        exact ⟨u,v, fun h => huv (Bool.not_inj h)⟩
      have hc := hcut s' hs' f hf0 hfsparse
      have hout : outMass s' x = μ (fun S => f S * outMass s'
          (hit (V := E × Fin L) (layered σ π S))) := by
        rw [show x = fun u v => μ (fun S => f S *
          hit (V := E × Fin L) (layered σ π S) u v) from funext fun u => funext fun v => hx u v]
        exact outMass_linear (fun S => layered σ π S) μ f s'
      have heq : (fun S => f S *
          (outMass s' (hit (V := E × Fin L) (layered σ π S)) - 1)) =
          (fun S => f S * outMass s'
            (hit (V := E × Fin L) (layered σ π S))) - f := by
        funext S
        change f S * (outMass s' (hit (layered σ π S)) - 1) =
          f S * outMass s' (hit (layered σ π S)) - f S
        ring
      rw [heq, μ.map_sub, ← hout, ← hq] at hc
      have hin : outMass s' x =
          ∑ u, ∑ v, if s u = false ∧ s v = true then x u v else 0 := by
        unfold outMass s'
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        cases s u <;> cases s v <;> simp
      rw [hin] at hc
      exact sub_nonneg.mp hc

#print axioms layered_directedSA

end

end DirectedGap
