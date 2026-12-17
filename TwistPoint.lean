import TwistBlocks
import TwinCuts
import TwistTour

/-!
# Cut weights of the twisted prism

Cuts with two or more vertices on each side have weight 8/3 or more.
The point has cost 179/9 on the same metric that has tour cost 20.
-/

namespace TwistedPrism
open Finset FractionalCuts HalfCuts
noncomputable section

theorem cut_lower (S : Finset (Fin 18)) (h : large S) : 8/3 ≤ cutWeight point S :=
  twin_cuts node symmetric diagonal rows small (fun a b he v => by simp [point,he])
    blocks S h.1 h.2

theorem feasible : SubtourFeasible point := by
  have hd (v : Fin 18) : degree point v = 2 := by
    rw [← rows v,← sum_add_sum_compl {v} (point v)]
    simp [degree,cutWeight,crossWeight,diagonal]
  refine ⟨symmetric,diagonal,nonnegative,hd,?_⟩
  intro S hs hp
  have hone (T : Finset (Fin 18)) (ht : T.Nonempty) (hn : ¬ 2 ≤ T.card) :
      cutWeight point T = 2 := by
    have hh := card_pos.mpr ht
    obtain ⟨v,rfl⟩ := card_eq_one.mp (by omega : T.card = 1)
    exact hd v
  by_cases hl : 2 ≤ S.card
  · by_cases hr : 2 ≤ Sᶜ.card
    · linarith [cut_lower S ⟨hl,hr⟩]
    rw [← cutWeight_compl symmetric,hone _ (nonempty_iff_ne_empty.mpr (by simpa using hp)) hr]
  rw [hone S hs hl]

theorem point_cost : objective cost point = 179/9 := by
  linarith [cost_identity feasible,value]

#print axioms cut_lower
#print axioms feasible
#print axioms point_cost
end
end TwistedPrism
