import CyclePairSamples
import PinIncidence

/-!
# Two children with two edges between them

The first two root edges meet child zero. The other two meet child one.
At each child the top edge of each column comes first.
-/
namespace CutParityLaw.Cycle

open Finset

noncomputable section

def ends : Fin 4 → Fin 2 × Fin 4 := ![(0,0),(0,2),(1,1),(1,3)]

def link : Bool → (Fin 2 × Fin 4) × (Fin 2 × Fin 4)
  | false => ((0,3),(1,2))
  | true => ((0,1),(1,0))

theorem pins_once : Function.Bijective (pinList ends link) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

theorem outer_bits (k : Fin 3) (x : PairSample) (j : Fin 4) :
    parity (pairChild k x (ends j).1) (ends j).2 = parity (pairParent k x) j := by
  decide +revert

theorem inner_bits (k : Fin 3) (x : PairSample) (b : Bool) :
    (parity (pairChild k x (link b).1.1) (link b).1.2).toNat = pairUse k x 1 b % 2 ∧
    (parity (pairChild k x (link b).2.1) (link b).2.2).toNat = pairUse k x 1 b % 2 := by
  decide +revert

theorem link_connected (k : Fin 3) (x : PairSample) :
    RailBridge.Connected (lower link) (univ.filter fun b => 0 < pairUse k x 1 b) := by
  intro f hf i j
  have he : f 0 = f 1 := by
    have h := pair_use_positive k x 1
    by_cases ht : 0 < pairUse k x 1 false
    · exact hf false (mem_filter.mpr ⟨mem_univ _,ht⟩)
    exact hf true (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  fin_cases i <;> fin_cases j <;> simp [he]

#print axioms pins_once
#print axioms outer_bits
#print axioms inner_bits
#print axioms link_connected

end
end CutParityLaw.Cycle
