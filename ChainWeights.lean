import CliqueChain

/-!
# Contributions to a chain cut

One handle contributes the cut weight of its triangle and its three unit edges.
The last term comes from the complete graph on the leaves.
-/

namespace CliqueChain
open Finset FractionalCuts CutObjectives
noncomputable section

variable {h : ℕ}

/-- Cost of a cut in one triangle and its three incident unit edges. -/
def piece (S : Finset (City h)) (i : Fin h) : ℝ :=
  (∑ a : Fin 3, ∑ b : Fin 3,
    delta S (.inl (i,a)) (.inl (i,b)) * point (.inl (i,a)) (.inl (i,b))) / 2 +
  ∑ a : Fin 3, delta S (.inl (i,a)) (.inr (port i a))

/-- Cost of a cut in the complete graph on the leaves. -/
def outside (S : Finset (City h)) : ℝ :=
  (∑ j : Tooth h, ∑ k : Tooth h, delta S (.inr j) (.inr k) * outer j k) / 2

end
end CliqueChain
