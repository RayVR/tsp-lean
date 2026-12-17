import SpliceClosure
import TwistSeparation

/-!
# The twisted prism as a sum of splits

The five large cuts and 53 singleton cuts give the metric
after division by six and the ceiling operation.
The same certificate applies to each partition into 18 nonempty sets.
-/

namespace TwistedPrism
open Finset HalfCuts FractionalCuts
noncomputable section

private def copies (a : Fin 18) : ℕ := 6 * offset a - depth (↑sets) a - 2 * height a

private theorem sizes : (sets.length + ∑ a, copies a) = 58 := by
  decide +kernel

private theorem entries :
    ∀ a b : Fin 18, a ≠ b →
      let d := lengthSum (↑sets) a b + copies a + copies b
      d % 2 = 0 ∧ d / 2 ⌈/⌉ 3 = distance a b := by
  dsimp only
  decide +kernel

theorem certificate :
    ∃ M : Multiset (Finset (Fin 18)),
      (∀ S ∈ M, S.Nonempty ∧ S ≠ univ) ∧
      (∀ a b, Even (lengthSum M a b)) ∧ M.card = 58 ∧ treePrice M 3 = cost := by
  have hp : ∀ S ∈ (↑sets : Multiset (Finset (Fin 18))), S.Nonempty ∧ S ≠ univ :=
    fun S hS => (proper S (by simpa using hS)).proper
  obtain ⟨M,hm,hl,hc⟩ := add_singletons (by decide) _ hp copies
  refine ⟨M,hm,?_,hc.trans sizes,?_⟩
  · intro a b
    by_cases h : a = b
    · simp [h,lengthSum,across]
    rw [hl a b h,Nat.even_iff]
    exact (entries a b h).1
  · funext a b
    by_cases h : a = b
    · simp [h,treePrice,halfDist,lengthSum,across,metric.1]
    simp only [treePrice,halfDist,hl a b h,(entries a b h).2,cost]

theorem pull_bound {W : Type} [Fintype W] [DecidableEq W]
    (f : W → Fin 18) (hf : Function.Surjective f)
    {z : W → W → ℝ} (hz : SubtourFeasible z) (hd : Denominator 3 z) :
    20 ≤ objective (fun a b => cost (f a) (f b)) z := by
  have hn : 3 ≤ Fintype.card W := le_trans (by decide) (Fintype.card_le_of_surjective f hf)
  obtain ⟨M,hm,he,hc,hp⟩ := certificate
  have h := pull_price hz hn (by decide : 0 < 3) hd M hm he f hf
  rw [hp,hc,show (58 : ℕ) ⌈/⌉ 3 = 20 by decide] at h
  exact_mod_cast h

#print axioms certificate
#print axioms pull_bound
end
end TwistedPrism
