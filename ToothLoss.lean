import ToothIdentity
import CliqueInternal
import CliqueSizes

/-!
# The loss at one tooth

The cut of a tooth, its part in no handle and each nonempty handle
intersection give one unit of the lower bound. The term `excess` counts edges
between different handles in the tooth.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {T : V → V → V → ℝ} {F G : Finset (Finset V)}

/-- The dual cut identity for a single tooth. -/
theorem tooth_cost (hs : ∀ a b, x a b = x b a) (F : Finset (Finset V))
    (hd : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) (A : Finset V) :
    2 * ((∑ H ∈ F, objective (internalAcross H A) x) + cutWeight x A) =
    objective (excess F A) x + cutWeight x A + cutWeight x (A ∩ (covered F)ᶜ) +
      ∑ H ∈ F, cutWeight x (A ∩ H) := by
  have hi := congrArg (fun c => objective c x) (funext fun a => funext fun b =>
    tooth_identity F hd A a b)
  simp only [objective_mul,objective_add,objective_sum,objective_delta hs] at hi
  exact hi

private theorem charge_inter (h : FullTurns x T) (hx : SubtourFeasible x)
    (F : Finset (Finset V)) (A : Finset V) (hb : 2 ≤ Aᶜ.card) :
    (∑ H ∈ F, payment T (charge (A ∩ H))) ≤
      4 * ((∑ H ∈ F, cutWeight x (A ∩ H)) - 2 * ((hits F A).card : ℝ)) := by
  have hle (H : Finset V) (_ : H ∈ F) : payment T (charge (A ∩ H)) ≤
      4 * (cutWeight x (A ∩ H) - 2 * (if (A ∩ H).Nonempty then 1 else 0)) := by
    by_cases hp : (A ∩ H).Nonempty
    · rw [if_pos hp,mul_one]
      exact h.charge_le hx _ hp (hb.trans (card_le_card
        (fun _ hv => mem_compl.mpr fun h' => mem_compl.mp hv (mem_inter.mp h').1)))
    · rw [not_nonempty_iff_eq_empty.mp hp]
      simp [payment,charge,cutWeight,crossWeight]
  have hi : (∑ H ∈ F, if (A ∩ H).Nonempty then (1:ℝ) else 0) = ((hits F A).card : ℝ) := by
    rw [← sum_filter]
    simp [hits]
  have he := sum_le_sum hle
  simp only [← mul_sum,sum_sub_distrib,hi] at he
  exact he

/-- The internal losses and the tooth loss use no more than eight times the slack. -/
theorem FullTurns.tooth_loss (h : FullTurns x T) (hx : SubtourFeasible x)
    (hc : CliqueTree F G) (A : Finset V) (ha : A ∈ G) :
    (∑ H ∈ F, payment T (insideTurn H A)) + loss T A ≤
      8 * ((∑ H ∈ F, objective (internalAcross H A) x) +
        cutWeight x A - (2 + ((hits F A).card : ℝ))) := by
  have hp : payment T (fun v a b => ∑ H ∈ F, insideTurn H A v a b) ≤
      payment T (fun v a b => (excess F A v a + excess F A v b) +
        charge (A ∩ (covered F)ᶜ) v a b + ∑ H ∈ F, charge (A ∩ H) v a b) :=
    h.pay_mono (inside_le F A)
  rw [payment_sum,payment_add,payment_add,h.arms,payment_sum] at hp
  obtain ⟨hn,hb⟩ := hc.tooth_sizes A ha
  have hbo : 2 ≤ (A ∩ (covered F)ᶜ)ᶜ.card :=
    hb.trans (card_le_card (fun _ hv => mem_compl.mpr fun h' => mem_compl.mp hv (mem_inter.mp h').1))
  have hi := charge_inter h hx F A hb
  have ho := h.charge_le hx _ (hc.outer A ha) hbo
  have he := tooth_cost hx.symm F hc.disjointH A
  linarith [h.cuts A hn hb]

#print axioms tooth_cost
#print axioms FullTurns.tooth_loss
end
end FractionalCuts
