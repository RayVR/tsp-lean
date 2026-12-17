import LayerDistance
import PadCycles
import SliceSquares
import LayerSystems

/-!
# Layers of arbitrary permutations

The number of layers depends on the order and the required accuracy.
It is independent of the order of the permutation on the base arcs.
Each copy can have more vertices on its fixed cycle.
-/

namespace DirectedGap
open Finset SubtourSquares

variable {E V W : Type} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]
    {D B L d : ℕ} [NeZero L]

private theorem pad_cuts (g : E → V × V) (hs : Function.Surjective fun e => (g e).1)
    (hc : ∀ x : V → Bool, (∃ u v, x u ≠ x v) →
      (D:ℝ) ≤ ∑ e, if x (g e).1 = true ∧ x (g e).2 = false then (1:ℝ) else 0)
    (σ π : Equiv.Perm E)
    (hσ : ∀ e, (g (σ e)).1 = (g e).1) (hπ : ∀ e, (g (π e)).1 = (g e).2)
    (hfib : ∀ x : E → Bool, (∀ e, x (σ e) = x e) → ∀ e f, (g e).1 = (g f).1 → x e = x f)
    (hconn : ∀ x : E → Bool, (∀ e, x (σ (π e)) = x e) → ∀ e f, x e = x f)
    (ι : (E × Fin L) ↪ W) (θ : Equiv.Perm W)
    (hθ : ∀ x : W → Bool, (∀ u, u ∉ Set.range ι → x (θ u) = x u) →
      (∀ u, x (θ u) = x u) ∧ ∀ v, ∃ a ∈ Set.range ι, x a = x v)
    (x : W → Bool) (hx : ∃ u v, x u ≠ x v) :
    let h := fun S => outMass x (hit (pad ι θ (layered σ π S)))
    ((∀ S : Finset (Fin L), S.card ≤ 1 → 1 ≤ h S) ∧
      (∀ S, h S < 1 → ∀ T, T.card = S.card → T ≠ S → 2 ≤ h T)) ∨
      ∀ S, (D:ℝ)*S.card ≤ h S := by
  intro h
  by_cases ha : ∀ S, 1 ≤ h S
  · exact .inl ⟨fun S _ => ha S,fun S hS => False.elim (not_lt_of_ge (ha S) hS)⟩
  push_neg at ha
  obtain ⟨S,hS⟩ := ha
  have hp := invariant_of_lt _ (pad_bijective ι θ _ (layered_bijective σ π S)) x hS
  obtain ⟨hi,hcover⟩ := hθ x fun u hu => by
    simpa only [pad_outside ι θ _ hu] using hp u
  have hx' : ∃ u v, (x ∘ ι) u ≠ (x ∘ ι) v := by
    obtain ⟨u,v,hne⟩ := hx
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := hcover u
    obtain ⟨_,⟨b,rfl⟩,hb⟩ := hcover v
    exact ⟨a,b,fun he => hne (ha.symm.trans (he.trans hb))⟩
  simp only [h,pad_mass ι θ _ x hi]
  refine (layer_cuts g hs hc σ π hσ hπ hfib hconn _ hx').imp_left fun hv => ?_
  refine ⟨?_,layer_distance σ π _ (hv ∅ (.inl rfl))⟩
  intro T ht
  apply hv
  obtain hzero | hone := (by omega : T.card = 0 ∨ T.card = 1)
  · exact .inl (card_eq_zero.mp hzero)
  · exact .inr (by rw [hone,pow_one])

/-- An order bound with no divisibility condition on the base permutation. -/
theorem padded_lift (g : E → V × V) (hs : Function.Surjective fun e => (g e).1)
    (hc : ∀ x : V → Bool, (∃ u v, x u ≠ x v) →
      (D:ℝ) ≤ ∑ e, if x (g e).1 = true ∧ x (g e).2 = false then (1:ℝ) else 0)
    (σ π : Equiv.Perm E)
    (hσ : ∀ e, (g (σ e)).1 = (g e).1) (hπ : ∀ e, (g (π e)).1 = (g e).2)
    (hfib : ∀ x : E → Bool, (∀ e, x (σ e) = x e) → ∀ e f, (g e).1 = (g f).1 → x e = x f)
    (hconn : ∀ x : E → Bool, (∀ e, x (σ (π e)) = x e) → ∀ e f, x e = x f)
    (ι : (E × Fin L) ↪ W) (θ : Equiv.Perm W)
    (hθ : ∀ x : W → Bool, (∀ u, u ∉ Set.range ι → x (θ u) = x u) →
      (∀ u, x (θ u) = x u) ∧ ∀ v, ∃ a ∈ Set.range ι, x a = x v)
    (hD : 2 ≤ D) (hB : 8 ≤ B) (hsize : 2*d ≤ B) (hL : 1+B*d^2+2*d < L) :
    let R := fun S => pad ι θ (layered σ π S)
    ∃ μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ,
      μ 1 = 1 ∧ (∀ f, (∀ S, 0 ≤ f S) → 0 ≤ μ f) ∧
      (D:ℝ) * μ (fun S => (S.card:ℝ)) ≤ 1 + 64/(B:ℝ) ∧
      DirectedSOS (d+1) (arcMoment R μ (2*(d+1))) := by
  classical
  intro R
  let φ : W → Fin L := Function.extend ι Prod.snd (fun _ => 0)
  have hbit (S T : Finset (Fin L)) (v : W) (hv : φ v ∈ S ↔ φ v ∈ T) : R S v = R T v := by
    by_cases h : v ∈ Set.range ι
    · obtain ⟨u,rfl⟩ := h
      simp only [φ,ι.injective.extend_apply] at hv
      simp only [R,pad_apply,layered,hv]
    · simp only [R,pad_outside ι θ _ h]
  have hl : 2 ≤ L := by omega
  obtain ⟨μ,hμ,hpos,hprice,happly⟩ := layer_tests (t := 0) (d := d) hl hD hB
    (by simp) (by omega)
  refine ⟨μ,hμ,hpos,hprice,layered_directedSOS (by omega) φ R
    (fun S => pad_bijective ι θ _ (layered_bijective σ π S))
    (fun S => pad_ne ι θ _ (layered_ne_self hl σ π S) hθ) hbit μ hμ hpos ?_⟩
  intro x hx I _ A w hA f hpoly
  let g' := fun S => outMass x (hit (R S))
  refine happly g' (fun S => f S ^ 2) ?_ (.inr ⟨f,rfl,hpoly⟩)
  have hcases := pad_cuts g hs hc σ π hσ hπ hfib hconn ι θ hθ x hx
  refine hcases.imp_left fun h => ⟨h.1 ∅ (by simp),?_⟩
  intro j hj
  by_cases hz : j = 0
  · subst j
    rw [← layerMean_zero]
    exact mean_le fun S hS => mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (h.1 S (by simpa using hS.le)))
  have hjd := Nat.le_of_lt_succ (mem_range.mp hj)
  have hs₁ : 2*d < 1+B*j^2 := by
    have hsq : 1 ≤ j^2 := one_le_pow₀ (by omega)
    have := Nat.le_mul_of_pos_right B hsq
    omega
  have hs₂ : 1+B*j^2+2*d < L := by
    have := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hjd 2)
    omega
  have hnonneg (S : Finset (Fin L)) : 0 ≤ g' S := by
    unfold g'
    rw [outMass_hit]
    exact sum_nonneg fun _ _ => by split <;> norm_num
  exact slice_square hs₁ hs₂ φ R hbit A w hA g' hnonneg h.2

#print axioms padded_lift

end DirectedGap
