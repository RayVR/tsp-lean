import PathLawGlue
import TourHull

/-!
# Parity state laws from the contracted tour hull

Remove the contracted vertex `none` from an integral tour point in
`TourHull.points (none : Option U)`.
The other arcs give a connected parity state on `U`.
Its endpoint counts are equal to the weights on the edges at `none`.
Its edge cost sum is equal to the internal objective for each symmetric cost table.
Thus, each point in `convexHull ℝ (TourHull.points (none : Option U))` gives a
finite probability law of connected parity states on `U`.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

/-- Get a connected parity state on `U` from an integral tour point on `Option U`.
The endpoints are the two neighbors of `none`.
The endpoint counts are equal to the weights on the edges at `none`.
The edge cost sum is equal to the internal objective for each symmetric cost table. -/
theorem tour_point_shore_state {U : Type} [Fintype U] [DecidableEq U]
    {y : Option U → Option U → ℝ}
    (hy : y ∈ TourHull.points (none : Option U)) :
    ∃ (E : Type) (_ : Fintype E) (g : E → U × U) (a b : U),
      (∀ f : U → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = f a + f b) ∧
      (∀ f : U → Bool, (∀ e, f (g e).1 = f (g e).2) → ∀ x y, f x = f y) ∧
      (∀ u : U, endpointCount a b u = y none (some u)) ∧
      (∀ c : U → U → ℝ, (∀ u v, c u v = c v u) →
        (∑ e, c (g e).1 (g e).2) =
          FractionalCuts.objective c (fun u v => y (some u) (some v))) := by
  obtain ⟨hfeas, _, l, hl, hobj⟩ := hy
  obtain ⟨σ, harc, hconnσ, _⟩ := TourDecomposition.exists_perm_of_isTour (none : Option U) l hl
  have hU_nonempty : Nonempty U := by
    by_contra hempty
    haveI : IsEmpty U := not_nonempty_iff.mp hempty
    have hrow := hfeas.row_sum (none : Option U)
    rw [Fintype.sum_option, hfeas.diag_zero none] at hrow
    simp at hrow
  obtain ⟨u₀⟩ := hU_nonempty
  have hσ_ne : σ none ≠ none := by
    intro hfix
    let s : Option U → Bool := fun z => decide (z = none)
    have hs : ∀ z : Option U, s (σ z) = s z := by
      intro z
      have hiff : σ z = none ↔ z = none :=
        ⟨fun h => σ.injective (h.trans hfix.symm), fun h => h.symm ▸ hfix⟩
      simp [s, hiff]
    have hconst := hconnσ s hs none (some u₀)
    simp [s] at hconst
  have hσ_symm_ne : σ.symm none ≠ none := by
    intro hfix
    have hnone : σ none = none := by
      calc
        σ none = σ (σ.symm none) := by rw [hfix]
        _ = none := σ.apply_symm_apply none
    exact hσ_ne hnone
  cases hσ_none : σ none with
  | none => exact (hσ_ne hσ_none).elim
  | some a =>
    cases hσ_symm_none : σ.symm none with
    | none => exact (hσ_symm_ne hσ_symm_none).elim
    | some b =>
      have hb : σ (some b) = none := by
        calc
          σ (some b) = σ (σ.symm none) := by rw [hσ_symm_none]
          _ = none := σ.apply_symm_apply none
      let E : Type := {u : U // u ≠ b}
      have hnext_ne (e : E) : σ (some e.1) ≠ none := by
        intro h
        have hsome : (some e.1 : Option U) = some b := σ.injective (h.trans hb.symm)
        exact e.2 (Option.some.inj hsome)
      let nextU : E → U := fun e => (σ (some e.1)).get (Option.isSome_iff_ne_none.mpr (hnext_ne e))
      have hnext (e : E) : σ (some e.1) = some (nextU e) := by
        dsimp [nextU]
        exact (Option.some_get (Option.isSome_iff_ne_none.mpr (hnext_ne e))).symm
      let g : E → U × U := fun e => (e.1, nextU e)
      have hsum_E {M : Type} [AddCommMonoid M] (φ : U → M) :
          (∑ u ∈ univ.erase b, φ u) = ∑ e : E, φ e.1 := by
        have hsub : (∑ e : E, φ e.1) =
            ∑ u ∈ univ.filter (fun u : U => u ≠ b), φ u := by
          symm
          exact Finset.sum_subtype (univ.filter fun u : U => u ≠ b)
            (fun u => by simp [E]) φ
        have hfilter : univ.filter (fun u : U => u ≠ b) = univ.erase b := by
          ext u
          simp [ne_comm]
        rw [hsub, hfilter]
      have hpar : ∀ f : U → ZMod 2, (∑ e : E, (f (g e).1 + f (g e).2)) = f a + f b := by
        intro f
        let F : Option U → ZMod 2
          | none => 0
          | some u => f u
        have htotal : (∑ z : Option U, (F z + F (σ z))) = 0 := by
          rw [sum_add_distrib, Equiv.sum_comp σ F]
          exact zmod_two_double (∑ z : Option U, F z)
        have hsplit : (∑ z : Option U, (F z + F (σ z))) =
            f a + (f b + ∑ e : E, (f (g e).1 + f (g e).2)) := by
          rw [Fintype.sum_option]
          rw [← add_sum_erase univ (fun u : U => F (some u) + F (σ (some u))) (mem_univ b)]
          rw [hsum_E (fun u => F (some u) + F (σ (some u)))]
          simp only [F, hσ_none, hb, zero_add, add_zero]
          congr 2
          refine sum_congr rfl fun e _ => ?_
          rw [hnext e]
        have hzero : f a + (f b + ∑ e : E, (f (g e).1 + f (g e).2)) = 0 :=
          hsplit.symm.trans htotal
        calc
          (∑ e : E, (f (g e).1 + f (g e).2))
              = (f a + f b) + (f a + (f b + ∑ e : E, (f (g e).1 + f (g e).2))) := by
                have ha2 : f a + f a = 0 := zmod_two_double (f a)
                have hb2 : f b + f b = 0 := zmod_two_double (f b)
                calc
                  (∑ e : E, (f (g e).1 + f (g e).2))
                      = (f a + f a) + (f b + f b) + ∑ e : E, (f (g e).1 + f (g e).2) := by
                        rw [ha2, hb2, zero_add, zero_add]
                  _ = (f a + f b) + (f a + (f b + ∑ e : E, (f (g e).1 + f (g e).2))) := by
                        ring
          _ = f a + f b := by rw [hzero, add_zero]
      have hconn : ∀ f : U → Bool, (∀ e : E, f (g e).1 = f (g e).2) → ∀ x y : U, f x = f y := by
        intro f hf
        have hab_eq : f a = f b := by
          let k : U → ZMod 2 := fun u => if f u then 1 else 0
          have hsum0 : (∑ e : E, (k (g e).1 + k (g e).2)) = 0 := by
            refine sum_eq_zero fun e _ => ?_
            have hke : k (g e).1 = k (g e).2 := by simp [k, hf e]
            rw [hke]
            exact zmod_two_double _
          have hk_eq : k a + k b = 0 := (hpar k).symm.trans hsum0
          cases hfa : f a <;> cases hfb : f b
          · rfl
          · exfalso
            simp [k, hfa, hfb] at hk_eq
          · exfalso
            simp [k, hfa, hfb] at hk_eq
          · rfl
        let F : Option U → Bool
          | none => f b
          | some u => f u
        have hF : ∀ z : Option U, F (σ z) = F z := by
          intro z
          cases z with
          | none =>
            rw [hσ_none]
            exact hab_eq
          | some u =>
            by_cases hub : u = b
            · subst hub
              rw [hb]
            · have he := hnext ⟨u, hub⟩
              rw [he]
              exact (hf ⟨u, hub⟩).symm
        intro x y
        exact hconnσ F hF (some x) (some y)
      have harc_sum (C : Option U → Option U → ℝ) (hCsym : ∀ x z, C x z = C z x) :
          FractionalCuts.objective C y = ∑ z : Option U, C z (σ z) := by
        rw [hobj C hCsym, ← TourDecomposition.sum_arcs_eq_pathCost C none l hl]
        have harc_img : (SelectedCutTours.arcs (none : Option U) l none).toFinset =
            univ.image (fun z : Option U => (z, σ z)) := by
          ext ⟨x, z⟩
          simp [harc]
        rw [harc_img, sum_image (by intro x _ z _ h; exact (Prod.mk.inj h).1)]
      have hend : ∀ u : U, endpointCount a b u = y none (some u) := by
        intro u
        let C : Option U → Option U → ℝ := FractionalCuts.edgeInd (none : Option U) (some u)
        have hCsym : ∀ x z, C x z = C z x := by
          intro x z
          unfold C FractionalCuts.edgeInd
          rw [add_comm]
          congr 1 <;> simp [and_comm]
        have hy_eq : y none (some u) = ∑ z : Option U, C z (σ z) := by
          rw [← CutObjectives.objective_edge_value hfeas.symm none (some u)]
          exact harc_sum C hCsym
        have hsumC : (∑ z : Option U, C z (σ z)) = endpointCount a b u := by
          unfold C FractionalCuts.edgeInd endpointCount
          rw [sum_add_distrib]
          have h1 : (∑ z : Option U, if z = none ∧ σ z = some u then (1 : ℝ) else 0) =
              if a = u then 1 else 0 := by
            have hpt : ∀ z : Option U,
                (if z = none ∧ σ z = some u then (1 : ℝ) else 0) =
                  if z = none then (if a = u then 1 else 0) else 0 := by
              intro z
              by_cases hz : z = none
              · subst hz
                simp [hσ_none]
              · simp [hz]
            simp_rw [hpt]
            simp
          have h2 : (∑ z : Option U, if z = some u ∧ σ z = none then (1 : ℝ) else 0) =
              if b = u then 1 else 0 := by
            have hpt : ∀ z : Option U,
                (if z = some u ∧ σ z = none then (1 : ℝ) else 0) =
                  if z = some u then (if b = u then 1 else 0) else 0 := by
              intro z
              by_cases hz : z = some u
              · subst hz
                have hiff : σ (some u) = none ↔ b = u := by
                  constructor
                  · intro h
                    have hsome : (some u : Option U) = some b := σ.injective (h.trans hb.symm)
                    exact (Option.some.inj hsome).symm
                  · intro h
                    subst h
                    exact hb
                simp [hiff]
              · simp [hz]
            simp_rw [hpt]
            simp
          rw [h1, h2]
        rw [hy_eq, hsumC]
      have hcost : ∀ c : U → U → ℝ, (∀ u v, c u v = c v u) →
          (∑ e : E, c (g e).1 (g e).2) =
            FractionalCuts.objective c (fun u v => y (some u) (some v)) := by
        intro c hc
        let C : Option U → Option U → ℝ
          | some u, some v => c u v
          | _, _ => 0
        have hCsym : ∀ x z, C x z = C z x := by
          intro x z
          cases x <;> cases z <;> simp [C, hc]
        have hobjC : FractionalCuts.objective C y =
            FractionalCuts.objective c (fun u v => y (some u) (some v)) := by
          unfold FractionalCuts.objective
          congr 1
          rw [Fintype.sum_option]
          have hnone_row : (∑ z : Option U, C none z * y none z) = 0 := by
            refine sum_eq_zero fun z _ => ?_
            cases z <;> simp [C]
          rw [hnone_row, zero_add]
          refine sum_congr rfl fun u _ => ?_
          rw [Fintype.sum_option]
          simp [C]
        have hsumC : (∑ z : Option U, C z (σ z)) = ∑ e : E, c (g e).1 (g e).2 := by
          rw [Fintype.sum_option]
          have hnone_term : C none (σ none) = 0 := by
            rw [hσ_none]
          rw [hnone_term, zero_add]
          rw [← add_sum_erase univ (fun u : U => C (some u) (σ (some u))) (mem_univ b)]
          have hb_term : C (some b) (σ (some b)) = 0 := by
            rw [hb]
          rw [hb_term, zero_add, hsum_E (fun u => C (some u) (σ (some u)))]
          refine sum_congr rfl fun e _ => ?_
          rw [hnext e]
        rw [← hobjC, harc_sum C hCsym, hsumC]
      exact ⟨E, inferInstance, g, a, b, hpar, hconn, hend, hcost⟩

/-- Get a finite probability law of connected parity states on `U` from each point
in `convexHull ℝ (TourHull.points (none : Option U))`.
The expected endpoint counts are equal to the weights on the edges at `none`.
The expected internal cost is equal to the internal objective for each symmetric cost table. -/
theorem tour_hull_shore_law {U : Type} [Fintype U] [DecidableEq U]
    {y : Option U → Option U → ℝ}
    (hy : y ∈ convexHull ℝ (TourHull.points (none : Option U))) :
    ∃ (I : Type) (_ : Fintype I) (E : I → Type) (_ : ∀ i, Fintype (E i))
      (p : I → ℝ) (g : ∀ i, E i → U × U) (a b : I → U),
      (∀ i, 0 ≤ p i) ∧
      (∑ i, p i = 1) ∧
      (∀ i, 0 < p i → ∀ f : U → ZMod 2,
        (∑ e, (f (g i e).1 + f (g i e).2)) = f (a i) + f (b i)) ∧
      (∀ i, 0 < p i → ∀ f : U → Bool,
        (∀ e, f (g i e).1 = f (g i e).2) → ∀ x y, f x = f y) ∧
      (∀ u : U, expectedEndpoint p a b u = y none (some u)) ∧
      (∀ c : U → U → ℝ, (∀ u v, c u v = c v u) →
        (∑ i, p i * ∑ e, c (g i e).1 (g i e).2) =
          FractionalCuts.objective c (fun u v => y (some u) (some v))) := by
  obtain ⟨I, instI, p, z, hp0, hp1, hz, hval⟩ := mem_convexHull_iff_exists_fintype.mp hy
  letI : Fintype I := instI
  have hy_eval : ∀ x₁ x₂ : Option U, y x₁ x₂ = ∑ i : I, p i * z i x₁ x₂ := by
    intro x₁ x₂
    have hcm := congrFun (congrFun hval.symm x₁) x₂
    simpa [Finset.centerMass, hp1, Pi.smul_apply, smul_eq_mul, sum_apply] using hcm
  have hstates : ∀ i : I,
      ∃ (E : Type) (_ : Fintype E) (g : E → U × U) (a b : U),
        (∀ f : U → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = f a + f b) ∧
        (∀ f : U → Bool, (∀ e, f (g e).1 = f (g e).2) → ∀ x y, f x = f y) ∧
        (∀ u : U, endpointCount a b u = z i none (some u)) ∧
        (∀ c : U → U → ℝ, (∀ u v, c u v = c v u) →
          (∑ e, c (g e).1 (g e).2) =
            FractionalCuts.objective c (fun u v => z i (some u) (some v))) :=
    fun i => tour_point_shore_state (hz i)
  choose E instE g a b hpar hconn hend hcost using hstates
  refine ⟨I, instI, E, instE, p, g, a, b, hp0, hp1, fun i _ => hpar i, fun i _ => hconn i, ?_, ?_⟩
  · intro u
    unfold expectedEndpoint
    rw [hy_eval none (some u)]
    refine sum_congr rfl fun i _ => ?_
    rw [hend i u]
  · intro c hc
    calc
      (∑ i : I, p i * ∑ e : E i, c (g i e).1 (g i e).2)
          = ∑ i : I, p i * FractionalCuts.objective c (fun u v => z i (some u) (some v)) := by
            refine sum_congr rfl fun i _ => ?_
            rw [hcost i c hc]
      _ = ∑ i : I, p i * ((1 / 2 : ℝ) * ∑ u : U, ∑ v : U, c u v * z i (some u) (some v)) := rfl
      _ = (1 / 2 : ℝ) * ∑ i : I, ∑ u : U, ∑ v : U, c u v * (p i * z i (some u) (some v)) := by
            rw [mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [mul_left_comm, mul_sum]
            congr 1
            refine sum_congr rfl fun u _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun v _ => by ring
      _ = (1 / 2 : ℝ) * ∑ u : U, ∑ v : U, ∑ i : I, c u v * (p i * z i (some u) (some v)) := by
            congr 1
            rw [sum_comm]
            refine sum_congr rfl fun u _ => sum_comm
      _ = (1 / 2 : ℝ) * ∑ u : U, ∑ v : U, c u v * ∑ i : I, p i * z i (some u) (some v) := by
            congr 1
            refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => (mul_sum _ _ _).symm
      _ = FractionalCuts.objective c (fun u v => y (some u) (some v)) := by
            unfold FractionalCuts.objective
            congr 1
            refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
            dsimp only
            rw [hy_eval (some u) (some v)]

#print axioms tour_point_shore_state
#print axioms tour_hull_shore_law

end
end RailBridge
