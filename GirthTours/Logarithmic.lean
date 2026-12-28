import GirthTours.Lift
import GirthTours.PrimeDegrees
import GirthTours.Prices

/-!
# A logarithmic girth test for four thirds

The graph input concerns the piece after removal of one vertex.
It asks for unbounded orders with the degree, cut, port and
small set bounds below. The theorem states this input as a hypothesis.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap Join FractionalCuts
noncomputable section

variable {V E W D : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    {g : E → V × V} {h : D → W × W} {k L d : ℕ} {a : Fin k → W}

open scoped Classical

open Layers TSPRealTours

variable (pieces : ∀ M : ℕ,
      ∃ (W D : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype D)
        (h : D → W × W) (a : Fin (d+d) → W) (c : W → Bool) (L : ℕ),
        M ≤ Fintype.card W ∧ 3 ≤ L ∧ (Fintype.card W)^4 ≤ (d+d-1)^(3*L) ∧
        Girth h L ∧
        (∀ U : Finset W, U.card+1 < L →
          (inside h U).card + (univ.filter fun p => a p ∈ U).card ≤ U.card) ∧
        (∀ f : W → Bool, PathSubtour.Nonconstant f → ∀ y : Bool,
          d+d ≤ boundary h f + ∑ p, jump (f (a p)) y) ∧
        (∀ q : W → ℕ, (∑ e, (q (h e).1 + q (h e).2)) + (∑ p, q (a p)) =
          (d+d) * ∑ w, q w) ∧
        (∀ e, c (h e).1 ≠ c (h e).2) ∧ (∀ p, c (a p) = false))

include pieces

theorem large_lift [Nonempty V] (hd : 0 < d)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hs : ∀ i j, ∃ n : ℕ, (d : ℝ) * x i j = (n : ℝ))
    (M : ℕ) :
    ∃ (U F : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Fintype F)
      (G : F → U × U) (p : U → V) (L : ℕ),
      M ≤ Fintype.card U ∧ 3 ≤ L ∧
      (Fintype.card U)^4 ≤ (Fintype.card V * 2)^4 * (d+d-1)^(3*L) ∧
      Function.Surjective p ∧
      (∃ z : U → Bool, ∀ e, z (G e).1 ≠ z (G e).2) ∧
      (∀ q : U → ℕ, (∑ e, (q (G e).1 + q (G e).2)) = (d+d) * ∑ u, q u) ∧
      (∀ f : U → Bool, PathSubtour.Nonconstant f → d+d ≤ boundary G f) ∧
      Girth G L ∧ SubtourFeasible (graphPoint (d+d) G) ∧
      ∀ w : V → V → ℝ, (∀ i j, w i j = w j i) → (∀ i, w i i = 0) →
        objective (fun i j => w (p i) (p j)) (graphPoint (d+d) G) = objective w x := by
  obtain ⟨W,D,hW,eW,hD,h,a,c,L,hn,hL,hl,hg,hp,hc,hr,he,ha⟩ := pieces M
  obtain ⟨U,F,hU,eU,hF,G,p,hu,hpi,hz,hd',hc',hg',hy,hcost⟩ :=
    girth_lift hx hd hs hg hp hc hr c he ha
  refine ⟨U,F,hU,eU,hF,G,p,L,?_,hL,?_,hpi,hz,hd',hc',hg',hy,hcost⟩
  · rw [hu]
    exact hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
  · rw [hu,mul_pow]
    exact Nat.mul_le_mul_left _ hl

#print axioms large_lift

theorem logarithmic_test (hd : 2 ≤ d)
    (H : ∀ (C : ℕ) (ε : ℝ), 0 < ε → ∃ M : ℕ,
      ∀ (U F : Type) [Fintype U] [DecidableEq U] [Fintype F] (G : F → U × U) (L : ℕ),
        3 ≤ Fintype.card U → M ≤ Fintype.card U → 3 ≤ L →
        (Fintype.card U)^4 ≤ C * (d+d-1)^(3*L) →
        (∃ z : U → Bool, ∀ e, z (G e).1 ≠ z (G e).2) →
        (∀ q : U → ℕ, (∑ e, (q (G e).1 + q (G e).2)) = (d+d) * ∑ u, q u) →
        (∀ f : U → Bool, PathSubtour.Nonconstant f → d+d ≤ boundary G f) →
        Girth G L → ∃ r, TourBudget G r (fun _ => (4/3+ε)*(1/d))) :
    ExpanderTest d := by
  intro _ ε hε
  refine ⟨0,?_⟩
  intro V E _ _ hn _ g hi hz hr hc _
  classical
  obtain ⟨z,hz⟩ := hz
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hl : ∀ e, (g e).1 ≠ (g e).2 := fun e he => hz _ (congrArg z he)
  let x := graphPoint (2*d) g
  have hx := graphPoint_feasible _ (by omega) g hl hr hc
  have ht (i j) : ∃ n : ℕ, (d : ℝ) * x i j = (n : ℝ) := by
    rcases graphPoint_simple (2*d) g hl (fun _ _ h => hi (Sym2.eq_iff.mpr h)) i j with h|h
    · exact ⟨0,by simp [x,h]⟩
    refine ⟨1,?_⟩
    unfold x
    rw [h]
    push_cast
    field_simp
    exact mul_comm _ _
  obtain ⟨M,hm⟩ := H ((Fintype.card V * 2)^4) ε hε
  obtain ⟨U,F,hU,eU,hF,G,p,L,hM,hL,hord,hpi,hz',hr',hc',hg',_,hcost⟩ :=
    large_lift pieces (by omega) hx ht M
  obtain ⟨r,htour⟩ := hm U F G L (hn.trans (Fintype.card_le_of_surjective p hpi))
    hM hL hord hz' hr' hc' hg'
  refine ⟨p r,?_⟩
  intro w hw h0 hp htri
  obtain ⟨l,h₁,h₂⟩ := htour (fun i j => w (p i) (p j)) (fun _ _ => hw _ _)
    (fun _ => h0 _) (fun _ _ => hp _ _) (fun _ _ _ => htri _ _ _)
  obtain ⟨l',hl',hcost'⟩ := DirectedProjection.exists_shortcut_tour p hpi w htri h₁
  refine ⟨l',hl',(hcost'.trans h₂).trans_eq ?_⟩
  have hs := hcost w hw h0
  rw [graphPoint_cost _ _ _ (fun i j => hw (p i) (p j)),graphPoint_cost _ _ _ hw,
    show d+d = 2*d by omega] at hs
  rw [← mul_sum,← mul_sum]
  exact congrArg (fun v => (4/3+ε)*(1/d)*v)
    (mul_left_cancel₀ (by positivity : (2:ℝ)/((2*d : ℕ) : ℝ) ≠ 0) hs)

#print axioms logarithmic_test

open FundamentalMatch PairMeanCost

/-- One size constant works at every order threshold. The metric is strict.
An optimal solution on the grid of step 1/k exists exactly for multiples of d. -/
theorem sharp (hd : 2 ≤ d) (heven : Even d)
    {ρ : ℝ} (hρ : 1 < ρ) (hhi : ρ < 4 / 3) :
    ∃ C : ℕ, ∀ M : ℕ, ∃ (U F : Type) (_ : Fintype U) (_ : DecidableEq U)
      (_ : Fintype F) (G : F → U × U) (L : ℕ) (w : U → U → ℝ) (r : U),
      M ≤ Fintype.card U ∧ 3 ≤ L ∧
      (Fintype.card U)^4 ≤ C * (d+d-1)^(3*L) ∧
      (∃ z : U → Bool, ∀ e, z (G e).1 ≠ z (G e).2) ∧
      (∀ q : U → ℕ, (∑ e, (q (G e).1 + q (G e).2)) = (d+d) * ∑ u, q u) ∧
      (∀ f : U → Bool, PathSubtour.Nonconstant f → d+d ≤ boundary G f) ∧
      Girth G L ∧
      let y := graphPoint (d+d) G
      (∀ i, w i i = 0) ∧ (∀ i j, w i j = w j i) ∧
      (∀ i j, i ≠ j → 1 ≤ w i j) ∧
      (∀ i j k, i ≠ j → j ≠ k → w i k < w i j + w j k) ∧
      IsLPOptimum w y ∧ 0 < objective w y ∧
      (∀ l, IsTour r l → ρ * objective w y ≤ pathCost w r l r) ∧
      (∃ l, IsTour r l ∧ ρ * objective w y = pathCost w r l r) ∧
      ∀ k : ℕ, 0 < k → ((∃ z, IsLPOptimum w z ∧ NatScaled k z) ↔ d ∣ k) := by
  let σ : ℝ := (ρ + 4 / 3) / 2
  have hs : ρ < σ := by unfold σ; linarith
  obtain ⟨V,hV,eV,R,x,c,hn,ho,hscale,_,_,hx,hl,⟨t,ht,he⟩,_,_,hden⟩ :=
    exact_ratio (hρ.trans hs) (show σ < 4 / 3 by unfold σ; linarith) hd heven
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨(Fintype.card V * 2)^4,fun M => ?_⟩
  obtain ⟨U,F,hU,eU,hF,G,p,L,hM,hL,hord,hpi,hz',hr',hc',hg',hy,hcost⟩ :=
    large_lift pieces (by omega) ho.optimum.1 hscale M
  letI : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le Fintype.one_lt_card (Fintype.card_le_of_surjective p hpi))
  have hl' (l) (ht' : IsTour R l) : σ * objective c x ≤ pathCost c R l R := by
    obtain ⟨z,hz,he'⟩ := TourHull.mem_of_tour hn ht'
    exact (hl z hz).trans_eq (he' c ho.symm)
  obtain ⟨l,ht',he'⟩ := ht.2.2
  obtain ⟨w,r,hw⟩ := positive_lift (d := d) hρ hs hpi ho hx hy
    (hcost c ho.symm ho.diag) hl' ⟨l,ht',he.trans (he' c ho.symm)⟩
    (fun k hk => (hden U p hpi k hk).1)
  exact ⟨U,F,hU,eU,hF,G,L,w,r,hM,hL,hord,hz',hr',hc',hg',hw⟩

#print axioms sharp

end
end RailBridge.GirthTours
