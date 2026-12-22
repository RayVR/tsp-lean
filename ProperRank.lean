import FirstTour
import FreeSpan
import IncidenceFlow
import MarkedAtoms
import SingletonCuts

/-!
# Repair rank from proper cuts

Proper cuts and singleton cuts bound the repair rank of an edge set.
-/

namespace RailBridge.Binary
open Finset Paired
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Each isolated vertex reduces the lower bound by one. -/
theorem repairRank_cut_bound (g : E → V × V) (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V) (P : Finset E) (hp : 0 < repairRank g ∅ P) :
    3 * repairRank g ∅ P + 2 ≤
      P.card + ((Uniform.clusters g Pᶜ univ).parts.filter fun A => A.card = 1).card := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hall := connected_of_four_cuts hg.cuts
  let Q := Uniform.clusters g Pᶜ univ
  let C := Q.parts
  let L := C.filter fun A => A.card = 1
  have hparts : C.card = repairRank g ∅ P + 1 := by
    simpa [C, Q] using Uniform.parts_repair hall ∅ P
  have hm : 2 ≤ C.card := by omega
  have hstar (v : V) : Uniform.border g {v} = Paired.star g v := by
    ext e
    simp [Uniform.mem_border, Paired.star]
  have h4 : ∀ v : V, (Uniform.border g {v}).card = 4 := by
    intro v
    rw [hstar v, hg.degree]
  have h6' : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (Uniform.border g A).card := by
    intro A hA hAc
    rw [Uniform.card_border_eq_boundary]
    exact h6 A hA (by simpa using hAc)
  have hbudget := Uniform.sparse_budget (g := g) Pᶜ h4 h6' (by simpa [C, Q] using hm)
  have hbudget' :
      4 * L.card + 6 * (C.card - L.card) ≤
        2 * P.card + (if C.card = 2 then 2 else 0) := by
    simpa [C, L, Q, show univ \ Pᶜ = P by ext; simp] using hbudget
  change 3 * repairRank g ∅ P + 2 ≤ P.card + L.card
  by_cases htwo : C.card = 2
  · rw [if_pos htwo] at hbudget'
    omega
  · rw [if_neg htwo] at hbudget'
    omega

#print axioms repairRank_cut_bound

end
end RailBridge.Binary
