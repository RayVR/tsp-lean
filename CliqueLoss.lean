import ToothLoss
import CliqueOutside
import ShortcutMix

/-!
# A single mixture for all clique trees

Each arm between teeth uses the uncovered part of the handle cost.
All other turns across handles are local to one tooth.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {F G : Finset (Finset V)}
variable {x : V → V → ℝ} {T : V → V → V → ℝ}

/-- Divide a handle cut into a free part and one part for each tooth. -/
theorem handle_cost (hs : ∀ a b, x a b = x b a) (H : Finset V) (G : Finset (Finset V)) :
    cutWeight x H = objective (uncovered H G) x + ∑ A ∈ G, objective (internalAcross H A) x := by
  have he : delta H = fun a b => uncovered H G a b + ∑ A ∈ G, internalAcross H A a b := by
    funext a b
    simp [uncovered]
  rw [← objective_delta hs,he,objective_add,objective_sum]

theorem loss_eight {a b d r : ℝ} (ha : 0 ≤ a) (hb : a ≤ 8 * (b-d))
    (hr : 0 ≤ r) (hr' : r ≤ 1/7) : (1+r)*d ≤ (1+r)*b - r*a := by
  have hs : 0 ≤ b-d := by linarith
  have hp : 0 ≤ 1-7*r := by linarith
  linarith [mul_nonneg hp hs,mul_le_mul_of_nonneg_left hb hr]

namespace FullTurns

variable (h : FullTurns x T) (hx : SubtourFeasible x)
include h hx

theorem clique_loss (hc : CliqueTree F G) :
    (∑ H ∈ F, loss T H) + (∑ A ∈ G, loss T A) ≤
      8 * ((∑ H ∈ F, cutWeight x H) + (∑ A ∈ G, cutWeight x A) -
        (3 * (G.card : ℝ) + F.card - 1)) := by
  have hp : (∑ A ∈ G, ((hits F A).card : ℝ)) + 1 = (F.card : ℝ) + G.card := by
    exact_mod_cast (show (∑ A ∈ G, (hits F A).card) + 1 = F.card + G.card by
      rw [CliqueTree.incidence_count F G,hc.size])
  have hu : 0 ≤ ∑ H ∈ F, objective (uncovered H G) x :=
    sum_nonneg fun H _ => objective_nonneg_of_entries hx (uncovered_nonneg H G hc.disjointT)
  have hH := sum_le_sum (s := F) fun H _ => loss_le_inside h H G hc.disjointT
  have hA := sum_le_sum fun A ha => h.tooth_loss hx hc A ha
  have he := sum_congr (s₁ := F) rfl fun H _ => handle_cost hx.symm H G
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hH hA he
  rw [sum_comm (s := F) (t := G)] at hH he
  linarith

theorem mix_clique {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/7) (hc : CliqueTree F G) :
    (1+r) * (3 * (G.card : ℝ) + F.card - 1) ≤
      (∑ H ∈ F, cutWeight (mix x T r) H) + ∑ A ∈ G, cutWeight (mix x T r) A := by
  have h0 := add_nonneg (sum_nonneg (s := F) fun H _ => h.loss_nonneg H)
    (sum_nonneg (s := G) fun A _ => h.loss_nonneg A)
  have hle := loss_eight h0 (h.clique_loss hx hc) hr hr'
  simp only [h.mix_cut hx,sum_sub_distrib,← mul_sum]
  linarith

end FullTurns

#print axioms FullTurns.clique_loss
#print axioms FullTurns.mix_clique
end
end FractionalCuts
