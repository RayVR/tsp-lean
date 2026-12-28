import GirthTours.Replacement

/-!
# A uniform bipartite lift with a prescribed lower bound on girth

Use one copy of the same piece for each of the two vertices
of a city. The choice of piece precedes the choice of metric.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap Join FractionalCuts
noncomputable section

variable {V E W D : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    {g : E → V × V} {h : D → W × W} {k L d : ℕ} {a : Fin k → W}

open scoped Classical

omit [DecidableEq D] in
theorem girth_lift [Nonempty V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hd : 0 < d) (hs : ∀ i j, ∃ n : ℕ, (d : ℝ) * x i j = (n : ℝ))
    {a : Fin (d+d) → W}
    (hg : Girth h L)
    (hp : ∀ U : Finset W, U.card+1 < L →
      (inside h U).card + (univ.filter fun p => a p ∈ U).card ≤ U.card)
    (hc : ∀ f : W → Bool, PathSubtour.Nonconstant f → ∀ y : Bool,
      d+d ≤ boundary h f + ∑ p, jump (f (a p)) y)
    (hr : ∀ q : W → ℕ, (∑ e, (q (h e).1 + q (h e).2)) + (∑ p, q (a p)) =
      (d+d) * ∑ w, q w)
    (c : W → Bool) (he : ∀ e, c (h e).1 ≠ c (h e).2) (ha : ∀ p, c (a p) = false) :
    ∃ (U F : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Fintype F)
      (G : F → U × U) (p : U → V),
      Fintype.card U = Fintype.card V * 2 * Fintype.card W ∧
      Function.Surjective p ∧
      (∃ z : U → Bool, ∀ e, z (G e).1 ≠ z (G e).2) ∧
      (∀ q : U → ℕ, (∑ e, (q (G e).1 + q (G e).2)) = (d+d) * ∑ u, q u) ∧
      (∀ f : U → Bool, PathSubtour.Nonconstant f → d+d ≤ boundary G f) ∧
      Girth G L ∧ SubtourFeasible (graphPoint (d+d) G) ∧
      ∀ w : V → V → ℝ, (∀ i j, w i j = w j i) → (∀ i, w i i = 0) →
        objective (fun i j => w (p i) (p j)) (graphPoint (d+d) G) = objective w x := by
  obtain ⟨E,hE,g,hcol,hdeg,hcut,hcost⟩ := twin_graph hx d hd hs
  classical
  have hl : ∀ e, (g e).1 ≠ (g e).2 := fun e he => hcol e (congrArg Prod.snd he)
  obtain ⟨t,ht⟩ := ports_exist g hl hdeg
  let U := Σ _ : V × Bool, W
  let p (u : U) := u.1.1
  let G := expansion g t (fun _ => W) (fun _ => D) (fun _ => h) (fun _ => a)
  let z (u : U) := xor u.1.2 (c u.2)
  have hz : ∀ e, z (G e).1 ≠ z (G e).2 := by
    rintro (e | ⟨v,e⟩)
    · simpa [z,G,expansion,external,ha] using hcol e
    · have hne := he e
      simp only [z,G,expansion]
      cases v.2 <;> simp [hne]
  have hb : ∀ f, PathSubtour.Nonconstant f → d+d ≤ boundary G f :=
    expansion_boundary (by omega) g hl hcut t ht (fun _ => W) (fun _ => D)
      (fun _ => h) (fun _ => a) (fun _ => hc)
  have hd' : ∀ q : U → ℕ, (∑ e, (q (G e).1 + q (G e).2)) = (d+d) * ∑ v, q v :=
    expansion_degree g t ht (fun _ => W) (fun _ => D) (fun _ => h)
      (fun _ => a) (fun _ => hr)
  have hl' (e) : (G e).1 ≠ (G e).2 := fun he => hz e (congrArg z he)
  refine ⟨U,_,inferInstance,inferInstance,inferInstance,G,p,?_,?_,⟨z,hz⟩,hd',hb,
    replacement_girth hl t ht hg hp,graphPoint_feasible _ (by omega) G hl' hd' hb,?_⟩
  · simp [U,Fintype.card_sigma,Fintype.card_prod]
  · exact fun v => ⟨⟨(v,false),a ⟨0,by omega⟩⟩,rfl⟩
  · intro w hsym hdiag
    rw [graphPoint_cost _ _ _ (fun i j => hsym (p i) (p j))]
    simpa only [p,G,Fintype.sum_sum_type,Fintype.sum_sigma,expansion,external,
      hdiag,sum_const_zero,add_zero] using hcost w hsym hdiag

#print axioms girth_lift

end
end RailBridge.GirthTours
