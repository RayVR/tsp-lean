import LinkPaths.Replace
import LinkPaths.GroupTours

/-!
# Twelve tours with two new triples at every vertex

The initial graph has minimum cut six. Each replacement retains
both marked triples. A connected partition of the links can fail.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank FractionalCuts TSPRealTours

namespace Spokes

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {a : B × Hub ≃ E × Bool}
    {q : (Σ _ : B, Fin 4) × Hub ≃ ((Σ _ : B, Cell) ⊕ E) × Bool}
    {U F : (Σ _ : B, Fin 4) → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (F i)]
    {d : ∀ i, F i → U i × U i} {t : ∀ i, Hub → U i}
    {k n : (Σ _ : B, Fin 4) → ℕ} {T : ∀ i, Fin (n i) → Fin 3 → F i}
    {W A : Type} [Fintype W] [Fintype A] [DecidableEq W] [DecidableEq A]
    {h : A → (Sigma U ⊕ W) × (Sigma U ⊕ W)}
    {l : A → Sigma F ⊕ ((Σ _ : B, Cell) ⊕ E)}
    {X : W → Finset ((Σ _ : B, Cell) ⊕ E)}

/-- Any network of minimum cut six permits two marked triples per
replacement. The class labels of the links are not inputs. -/
theorem tours [Nontrivial B]
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hq : baseSix q = varied a (fun _ => edge) (fun _ => port))
    (hg : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (ht : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, 6 + (P i).card ≤ k i)
    (H : Routes (varied q d t) h l)
    (hl : ∀ u, (h u).1 ≠ (h u).2)
    (hb : ∀ w, ∃ j : B × Fin 2, X w ⊆ triple j)
    (hX : ∀ w, (X w).card = 2)
    (hL : ∀ w u, u ∈ star h (.inr w) → ∃ e ∈ X w, l u = .inr e)
    (he : ∀ w e, e ∈ X w →
      ((star h (.inr w)).filter fun u => l u = .inr e).card = 2)
    (hn : ∀ v w u, u ∈ star h (.inr v) → u ∈ star h (.inr w) → X v = X w → v = w) :
    SubtourFeasible (graphPoint 4 h) ∧
    ∀ r, ∃ L : Fin 6 × Bool → List (Sigma U ⊕ W), (∀ i, IsTour r (L i)) ∧
      ∀ f : (Sigma U ⊕ W) → (Sigma U ⊕ W) → ℝ,
      (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
      (∀ i j, 0 ≤ f i j) → (∀ i j k, f i k ≤ f i j + f j k) →
      (∑ i, pathCost f r (L i) r) / 12 ≤ 4/3 * objective f (graphPoint 4 h) -
        (∑ e ∈ saved h l P, f (h e).1 (h e).2) / 6 := by
  have hd := distinct_ports h6
  obtain ⟨q',hq',_,z,S,hz,hi,hs,_⟩ :=
    network (orders_empty (c := fun _ => 0) hd h6) hd
  rw [hq',← hq] at hz
  letI : Nontrivial (Σ _ : B, Fin 4) := by
    obtain ⟨i,j,hij⟩ := exists_pair_ne B
    exact ⟨⟨⟨i,0⟩,⟨j,0⟩,fun h => hij (congrArg Sigma.fst h)⟩⟩
  have ha := ports_injective hq (varied_loopless hd (fun _ => loopless) (fun _ => port))
  exact order_group_tours ha ⟨disjoint,S,z,hz,hi,hs⟩ hg hr ht P hk H hl hb hX hL he hn

#print axioms tours

end Spokes

end
end RailBridge.SixBlock
