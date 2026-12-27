import SixBlocks.Varied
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

section
variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V]

def LinkBound (g : D ⊕ E → V × V) (k : ℕ) (c₀ : ℝ) : Prop :=
  SubtourFeasible (graphPoint 4 g) ∧
  ∀ r : V, ∃ L : Fin k × Bool → List V, (∀ i, IsTour r (L i)) ∧
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
    (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
    (∑ i, pathCost c r (L i) r) / (2 * k) ≤ c₀ * objective c (graphPoint 4 g) -
      (∑ e, c (g (.inr e)).1 (g (.inr e)).2) / k

theorem Repaired.link_bound [Nontrivial V] [DecidableEq D] [DecidableEq E]
    {k : ℕ} {g : D ⊕ E → V × V} {p : Fin k → D ⊕ E → Bool}
    {Z : Fin k × Bool → Finset (D ⊕ E)}
    (h : Repaired g p Z) (hk : 3 ≤ k)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : ∀ f : V → ℕ, (∑ e, (f (g e).1 + f (g e).2)) = 4 * ∑ v, f v)
    (hz : ∀ e, copies Z (.inr e) = 0) : LinkBound g k (1 + 2/(k : ℝ)) := by
  refine ⟨repaired_feasible h.even h.connected h.once (by simpa using hk) hl hr,fun r => ?_⟩
  obtain ⟨L,hL,hw⟩ := h.tours (by omega) (univ.image Sum.inr) (by
    rintro e he
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    exact hz u) r
  refine ⟨L,hL,fun c cs cz cn ct => ?_⟩
  have hsum := hw c cs cz cn ct
  rw [sum_image Sum.inr_injective.injOn] at hsum
  have hpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [div_le_iff₀ (by positivity)]
  field_simp
  rw [← mul_assoc,mul_div_cancel_right₀ _ hpos.ne']
  linarith only [hsum]

end

variable [Nontrivial B] [DecidableEq E]

section
variable {U A : B → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (A i)]
    {q : ∀ i, A i → U i × U i} {s : ∀ i, Hub → U i}
    {n : ℕ} {k m : B → ℕ} {T : ∀ i, Fin (m i) → Fin 3 → A i}

/-- A common lower bound on the numbers of choices fixes the ratio.
The vertices of the quotient can use different blocks. -/
theorem varied_tours (hn : 3 ≤ n)
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hl : ∀ i e, (q i e).1 ≠ (q i e).2)
    (hr : ∀ i v, incidences (q i) (s i) (fun _ => true) (fun _ => true) true v = 4)
    (hc : ∀ i, Choices (q i) (s i) (k i) (T i)) (hk : ∀ i, n ≤ k i) :
    LinkBound (varied a q s) n (1 + 2/(n : ℝ)) := by
  letI : Nontrivial (Sigma U) := by
    obtain ⟨i,j,h⟩ := exists_pair_ne B
    exact ⟨⟨⟨i,s i (false,0)⟩,⟨j,s j (false,0)⟩,fun e => h (congrArg Sigma.fst e)⟩⟩
  obtain ⟨p,D,h,_,hz,_⟩ := varied_rows (n := n) hd h6 hc (fun _ => ∅) (by simpa using hk)
  exact h.link_bound hn (varied_loopless hd hl s) (varied_regular a hr) hz

#print axioms varied_tours

end

theorem Choices.bound [DecidableEq F] [Nonempty W] {k m : ℕ} {T : Fin m → Fin 3 → F}
    (hc : Choices d t k T) (hk : 3 ≤ k)
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hl : ∀ e, (d e).1 ≠ (d e).2)
    (hr : ∀ v, incidences d t (fun _ => true) (fun _ => true) true v = 4) :
    LinkBound (assembly a d t) k (1 + 2/(k : ℝ)) := by
  obtain ⟨p,Z,h,_,hz⟩ := hc.rows hd h6
  exact h.link_bound hk (assembly_loopless hd hl t) (assembly_regular a hr) hz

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
