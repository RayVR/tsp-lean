import LinkPaths.Network
import LinkPaths.Repeats
import LinkPaths.Universal
import SixBlocks.LinkCycles

/-!
# Twelve tours with prescribed path classes

Only the links with new cities need a prescribed class.
The cut test applies to the graph of blocks before any path changes.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {a : B × Hub ≃ E × Bool} {c : E → Fin 3}
    {U F : B → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (F i)]
    {d : ∀ i, F i → U i × U i} {t : ∀ i, Hub → U i}
    {k n : B → ℕ} {T : ∀ i, Fin (n i) → Fin 3 → F i}
variable {W A : Type} [Fintype W] [Fintype A] [DecidableEq W] [DecidableEq A]
    {h : A → (Sigma U ⊕ W) × (Sigma U ⊕ W)} {l : A → Sigma F ⊕ E}
    {z : A → Fin 3} {m : W → Fin 3}
open FractionalCuts TSPRealTours

/-- The class condition only concerns D. Up to three repetitions work.
For larger sets use five unmarked exits per cut, or one connected
partition that puts all members of D in the same class. -/
theorem prescribed_tours [Nontrivial B]
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (D : Finset E)
    (hu : D.card ≤ (D.image c).card + 3 ∨
      (∀ S : Finset B, S.Nonempty → S ≠ univ → 5 ≤ (border (baseSix a) S \ D).card) ∨
      ∃ p : E → Fin 3, (∀ e ∈ D, p e = 0) ∧
        ∀ i, Connected (baseSix a) (univ.filter fun e => p e = i))
    (hg : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (ht : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, 6 + (P i).card ≤ k i)
    (H : Routes (varied a d t) h l) (M : Turns h z m)
    (hl : ∀ a, (h a).1 ≠ (h a).2)
    (hs : ∀ w u, u ∈ star h (.inr w) → ∃ e ∈ D, l u = .inr e ∧ z u = c e) :
    SubtourFeasible (graphPoint 4 h) ∧
    ∀ r, ∃ L : Fin 6 × Bool → List (Sigma U ⊕ W), (∀ i, IsTour r (L i)) ∧
      ∀ f : (Sigma U ⊕ W) → (Sigma U ⊕ W) → ℝ,
      (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
      (∀ i j, 0 ≤ f i j) → (∀ i j k, f i k ≤ f i j + f j k) →
      (∑ i, pathCost f r (L i) r) / 12 ≤ 4/3 * objective f (graphPoint 4 h) -
        (∑ e ∈ saved h l P, f (h e).1 (h e).2) / 6 := by
  have hc : ∃ p : E → Fin 3, (∀ e ∈ D, p e = c e) ∧
      ∀ i, Connected (baseSix a) (univ.filter fun e => p e = i) := by
    rcases hu with hr|hr|hr
    · exact Precolor.repeats D c (by simpa using six_border h6) (by simpa using hr)
    · refine Precolor.residual D c (by simpa using six_border h6) ?_
      intro S hs hn
      simpa using hr S hs hn
    exact (Precolor.universal D 0).mpr hr c
  obtain ⟨p,hp,hc⟩ := hc
  refine routed_tours hd hc hg hr ht P hk H M hl ?_
  intro w u hu
  obtain ⟨e,he,hl,hz⟩ := hs w u hu
  exact ⟨e,hl,hz.trans (hp e he).symm⟩

#print axioms prescribed_tours

end
end RailBridge.SixBlock
