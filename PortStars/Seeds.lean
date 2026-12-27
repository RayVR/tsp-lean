import PortStars.Rates
import ShoreSums.TenTours
import ShoreSums.NineTours
import FactorContacts.EightTours

/-!
# Starting distributions for repeated expansion

Only the initial graph needs a proper coloring and a girth bound.
The new vertices participate in the same distribution at each depth.
-/

namespace RailBridge.CycleMixture
open Finset Paired Uniform PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

open FactorSwap
variable [Nontrivial V]

theorem six_factor_budget (hg : Quartic g) (hc : ∃ k, Proper g k)
    (hG : Girth g 6) (hw : Ten.CutBound g) :
    Quartic g ∧ PairBudget g (fun _ => (112 - 1 : ℝ)/(6*112)) := by
  have h := coloring_budget (a := 13/70) (b := 37/224 - 13/(5600 * Fintype.card V))
    hg (hG.loopless (by decide)) hc (by norm_num) (by norm_num)
    (fun [_] => six_price hg hG hw)
  refine ⟨hg,h.mono fun _ => ?_⟩
  exact (sub_le_self _ (by positivity : (0:ℝ) ≤ 13/(5600 * Fintype.card V))).trans (by norm_num)

theorem ten_sum_budget (hg : Quartic g) (hc : ∃ k, Proper g k)
    (hG : Girth g 6) (hw : ShoreSum g 1999 200) :
    Quartic g ∧ PairBudget g (fun _ => (1000 - 1 : ℝ)/(6*1000)) := by
  have h := coloring_budget (a := 9/40) (b := 333/2000)
    hg (hG.loopless (by decide)) hc (by norm_num) (by norm_num)
    (fun [_] => hw.ten_price hg hG)
  refine ⟨hg,h.mono fun _ => ?_⟩
  norm_num

theorem nine_sum_budget (hg : Quartic g) (hc : ∃ k, Proper g k)
    (hG : Girth g 8) (hw : ShoreSum g 108 12) :
    Quartic g ∧ PairBudget g (fun _ => (762 - 1 : ℝ)/(6*762)) := by
  have h := coloring_budget (a := 85/254) (b := 761/4572)
    hg (hG.loopless (by decide)) hc (by norm_num) (by norm_num)
    (fun [_] => hw.nine_price hg hG)
  refine ⟨hg,h.mono fun _ => ?_⟩
  norm_num

theorem girth_eight_budget (hg : Quartic g) (hc : ∃ k, Proper g k)
    (hG : Girth g 8)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card) :
    Quartic g ∧ PairBudget g (fun _ => (4072 - 1 : ℝ)/(6*4072)) := by
  have h := coloring_budget (a := 194/509) (b := 1357/8144 - 1357/(8144 * Fintype.card V))
    hg (hG.loopless (by decide)) hc (by norm_num) (by norm_num)
    (fun [_] => girth_eight_price hg hG h8)
  refine ⟨hg,h.mono fun _ => ?_⟩
  exact (sub_le_self _ (by positivity : (0:ℝ) ≤ 1357/(8144 * Fintype.card V))).trans (by norm_num)

#print axioms six_factor_budget
#print axioms ten_sum_budget
#print axioms nine_sum_budget
#print axioms girth_eight_budget

end
end RailBridge.CycleMixture
