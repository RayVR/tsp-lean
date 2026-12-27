import SixBlocks.Regular
import SixBlocks.SixCities
import SixBlocks.EightCities

/-!
# Tour lists for six and eight cities per block

At each start the list is common to all symmetric metrics.
Each link saves one over the number of complementary pairs.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B E W F : Type} [Fintype B] [Fintype E] [Fintype W] [Fintype F]
    {a : B × Hub ≃ E × Bool} {d : F → W × W} {t : Hub → W}

open TSPRealTours FractionalCuts

variable [DecidableEq W] [DecidableEq B]

def LinkBound (g : NetEdge B F E → (B × W) × (B × W)) (k : ℕ) (c₀ : ℝ) : Prop :=
  SubtourFeasible (graphPoint 4 g) ∧
  ∀ r : B × W, ∃ L : Fin k × Bool → List (B × W), (∀ i, IsTour r (L i)) ∧
    ∀ c : B × W → B × W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
    (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
    (∑ i, pathCost c r (L i) r) / (2 * k) ≤ c₀ * objective c (graphPoint 4 g) -
      (∑ e, c (g (.inr e)).1 (g (.inr e)).2) / k

variable [Nontrivial B] [DecidableEq E]

theorem Choices.bound [DecidableEq F] [Nonempty W] {k : ℕ} (hc : Choices d t k) (hk : 3 ≤ k)
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hl : ∀ e, (d e).1 ≠ (d e).2)
    (hr : ∀ v, incidences d t (fun _ => true) (fun _ => true) true v = 4) :
    LinkBound (assembly a d t) k (1 + 2/(k : ℝ)) := by
  refine ⟨hc.feasible hk hd h6 hl hr,fun r => ?_⟩
  obtain ⟨L,hL,hw⟩ := hc.tours (by omega) hd h6 r
  refine ⟨L,hL,fun c cs cz cn ct => ?_⟩
  have h := hw c cs cz cn ct
  have hpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [div_le_iff₀ (by positivity)]
  field_simp
  rw [← mul_assoc,mul_div_cancel_right₀ _ hpos.ne']
  linarith only [h]

theorem sixteen_tours (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    LinkBound (graphSix a) 8 (5/4) := by
  have he : graphSix a = assembly a corners id := by
    funext e
    rcases e with ⟨i,e⟩|e <;> rfl
  rw [he]
  have h := eight_choices.bound (by decide) hd h6 (by simp [corners]) (by decide +kernel)
  norm_num at h
  exact h

theorem twenty_four_tours (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    LinkBound (assembly a eight_edges eight_ports) 12 (7/6) := by
  have h := twelve_choices.bound (by decide) hd h6 (by decide) (by decide +kernel)
  norm_num at h
  exact h

#print axioms Choices.bound
#print axioms sixteen_tours
#print axioms twenty_four_tours

end
end RailBridge.SixBlock
