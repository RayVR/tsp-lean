import LayerTests
import LayerObjective
import DirectedSALift
import DirectedSOSLift

/-!
The same positive linear functional satisfies the two standard directed lifts.
All nonempty sets in its support give the same permutation after a full sequence of layers.
-/

namespace DirectedGap

theorem joint_lift {V E : Type} [Fintype E] [DecidableEq E] {D B L t d : ℕ} [NeZero L]
    (g : E → V × V) (hs : Function.Surjective fun e => (g e).1)
    (hc : ∀ x : V → Bool, (∃ u v, x u ≠ x v) →
      (D:ℝ) ≤ ∑ e, if x (g e).1 = true ∧ x (g e).2 = false then (1:ℝ) else 0)
    (σ π : Equiv.Perm E)
    (hσ : ∀ e, (g (σ e)).1 = (g e).1) (hπ : ∀ e, (g (π e)).1 = (g e).2)
    (hfib : ∀ x : E → Bool, (∀ e, x (σ e) = x e) → ∀ e f, (g e).1 = (g f).1 → x e = x f)
    (hconn : ∀ x : E → Bool, (∀ e, x (σ (π e)) = x e) → ∀ e f, x e = x f)
    (hpow : π ^ B = 1) (hD : 2 ≤ D) (hB : 8 ≤ B) (hL : 2 ≤ L)
    (ht : B*t ≤ L) (hd : 1+B*d^2 ≤ L) :
    ∃ μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ,
      μ 1 = 1 ∧
      (∀ f, (∀ S, 0 ≤ f S) → 0 ≤ μ f) ∧
      (D:ℝ) * μ (fun S => (S.card:ℝ)) ≤ 1 + 64/(B:ℝ) ∧
      DirectedSA t (arcMoment (fun S => layered σ π S) μ (t+1)) ∧
      DirectedSOS (d+1) (arcMoment (fun S => layered σ π S) μ (2*(d+1))) := by
  obtain ⟨μ,hn,hpos,hcard,happly⟩ := layer_tests hL hD hB ht hd
  have hc' (x : E × Fin L → Bool) (hx : ∃ u v, x u ≠ x v) :
      (∀ S : Finset (Fin L), S = ∅ ∨ (∃ j : ℕ, S.card = 1+B*j^2) →
          1 ≤ outMass x (hit (layered σ π S))) ∨
        ∀ S : Finset (Fin L), (D:ℝ) * S.card ≤ outMass x (hit (layered σ π S)) := by
    refine (layer_cuts g hs hc σ π hσ hπ hfib hconn x hx).imp_left ?_
    intro h S hS
    apply h
    exact hS.imp_right fun ⟨j,hj⟩ => by rw [hj,pow_add,pow_one,pow_mul,hpow,one_pow,mul_one]
  exact ⟨μ,hn,hpos,hcard,
    layered_directedSA hL σ π μ hn hpos (fun x hx => (happly _ (hc' x hx)).1),
    layered_directedSOS hL (by omega) σ π μ hn hpos (fun x hx => (happly _ (hc' x hx)).2)⟩

#print axioms joint_lift

end DirectedGap
