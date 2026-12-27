import OddRings.Nine
import OddRings.PoleCuts
import SixBlocks.Lists

/-!
# A network of odd blocks

Only the six-regular quotient needs a cut hypothesis.
The ratio is eleven ninths. The whole saving on the links survives.
The input need not be bipartite.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Branch Paired PairRank SixBlock Layers

abbrev links {B E : Type} (a : B × Hub ≃ E × Bool) := assembly a pole port

variable {B E : Type} [Fintype B] [Fintype E] [Nontrivial B]
    [DecidableEq B] [DecidableEq E] {a : B × Hub ≃ E × Bool}

theorem pole_degree (v : Site) :
    incidences pole port (fun _ => true) (fun _ => true) true v = 4 := by
  revert v
  decide +kernel

theorem eighteen_tours (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    LinkBound (links a) 9 (11/9) := by
  have h := nine_choices.bound (by decide) hd h6 (by decide) pole_degree
  norm_num at h
  exact h

omit [DecidableEq E] in
theorem network_cuts (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    (∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (links a) f) ∧ SixCuts (links a) := by
  have he (y : Site → Bool) b : minority (y ∘ port) b = rim y b := by
    simp only [minority,rim,Fintype.sum_prod_type,Fintype.sum_bool,port,
      Function.comp_apply,Bool.false_eq_true,↓reduceIte]
    exact add_comm _ _
  refine assemble_cuts h6 (fun y => (pole_bounds y).1) ?_ ?_
  · intro y b h
    rw [he]
    exact ((pole_bounds y).2 b).1 h
  intro y b h
  rw [he]
  exact ((pole_bounds y).2 b).2 h

omit [Nontrivial B] [DecidableEq B] [DecidableEq E] in
theorem network_expansion {K : ℕ} (he : Expands (baseSix a) K) :
    Expands (links a) (9*K+3) :=
  assemble_expands he (fun y => (pole_bounds y).1) port (by decide)

omit [Nontrivial B] [DecidableEq B] [DecidableEq E] [Fintype B] [Fintype E] in
theorem network_simple (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1)) :
    Function.Injective (fun e => s((links a e).1,(links a e).2)) := by
  apply assembly_simple hd
  · intro i j
    revert i j
    decide
  intro i j
  revert i j
  decide

#print axioms eighteen_tours
#print axioms network_cuts
#print axioms network_expansion
#print axioms network_simple

end
end RailBridge.OddRing
