import BranchingDemidenkoWitness

namespace BranchingDemidenkoWitness

/-- Kalmanson matrices satisfy the ordered-quartet inequality from `no_demidenko_order`,
so the 8-city witness also has no Kalmanson ordering. -/
theorem no_kalmanson_order (p : List V) (hp : p.Perm [0,1,2,3,4,5,6,7]) :
    ¬ (∀ a b c d, [a,b,c,d].Sublist p →
      cost a b + cost c d ≤ cost a c + cost b d ∧
      cost a d + cost b c ≤ cost a c + cost b d) :=
  fun H => no_demidenko_order p hp (fun a b c d h => (H a b c d h).1)

#print axioms no_kalmanson_order
end BranchingDemidenkoWitness
