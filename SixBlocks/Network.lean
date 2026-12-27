import SixBlocks.CutProjection
import SixBlocks.Tours
import TripleLines.Expanders

/-!
# Bipartite blocks on a network of minimum cut six
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

theorem network_cuts (hd : ∀ v, (star g v).card = 4)
    (hs : ∀ i, Separated g (block l i)) (hb : ∀ i, (border g (block l i)).card = 6)
    (hcut : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      6 ≤ (border (Prod.map l l ∘ g) A).card) :
    Quartic g ∧ SixCuts g := by
  have he (f : V → Bool) : Even (boundary g f) := by
    let U := univ.filter fun v => f v = true
    have h := quartic_border_even g U (fun v _ => hd v)
    rw [card_border_boundary,show (fun v => decide (v ∈ U)) = f by funext v; simp [U]] at h
    exact h
  refine ⟨⟨hd,?_⟩,(six_iff _).mpr ?_⟩
  · intro f hf
    refine le_of_not_gt fun h => ?_
    obtain ⟨b,hb⟩ := small_cut hd hs hb hcut f (by omega)
    obtain ⟨m,hm⟩ := he f
    have hsame (v) : f v = b := by
      have h₁ : jump (f v) b ≤ ∑ v, jump (f v) b :=
        single_le_sum (f := fun w => jump (f w) b) (fun _ _ => Nat.zero_le _) (mem_univ v)
      by_contra hn
      rw [jump,if_neg hn] at h₁
      omega
    obtain ⟨u,v,huv⟩ := hf
    exact huv ((hsame u).trans (hsame v).symm)
  intro f hf
  refine le_of_not_gt fun h => ?_
  obtain ⟨m,hm⟩ := he f
  obtain ⟨b,hb⟩ := small_cut hd hs hb hcut f (by omega)
  have hmin : 2 ≤ ∑ v, jump (f v) b := hf b
  omega

#print axioms network_cuts

omit [Fintype I] in
private theorem block_onto (hg : Quartic g) (hs : ∀ i, Separated g (block l i))
    (hb : ∀ i, (border g (block l i)).card = 6) : Function.Surjective l := by
  intro i
  have hh := (hs i).order hg (hb i)
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) hh)
  exact ⟨v,mem_block.mp hv⟩

open TSPRealTours FractionalCuts

/-- Replace the vertices of a six-regular network by bipartite blocks.
The lower bounds on internal cuts range from three to twelve.
All edges between blocks and one chosen edge per block keep their savings.
No bipartition of the whole graph is required. -/
theorem network_tours [Nontrivial V] (hd : ∀ v, (star g v).card = 4)
    (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ i, Separated g (block l i)) (hb : ∀ i, (border g (block l i)).card = 6)
    (hp : ∀ i, ∃ z : V → Bool, ∀ e ∈ inside g (block l i), z (g e).1 ≠ z (g e).2)
    (hcut : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      6 ≤ (border (Prod.map l l ∘ g) A).card)
    (Z : Finset E) (hz : ∀ i, (inside g (block l i) ∩ Z).card ≤ 1) (r : V) :
    SubtourFeasible (graphPoint 4 g) ∧ SixCuts g ∧
    ∃ L : Fin 2 × Fin 3 × Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (L i) r) / 12 ≤
        4 / 3 * objective c (graphPoint 4 g) - (∑ e ∈ Z ∪ changes g l, c (g e).1 (g e).2) / 6 := by
  obtain ⟨hg,h6⟩ := network_cuts hd hs hb hcut
  have hl := block_onto hg hs hb
  exact ⟨hg.feasible hloop,h6,
    quotient_tours hg hl (fun i => (hs i).responds hg hloop (hb i) (hp i)) hcut Z hz r⟩

#print axioms network_tours

/-- With at most m internal edges per block, the uniform margin
is one over three times m. The links retain their full savings. -/
theorem uniform_network [Nontrivial V] (hd : ∀ v, (star g v).card = 4)
    (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ i, Separated g (block l i)) (hb : ∀ i, (border g (block l i)).card = 6)
    (hp : ∀ i, ∃ z : V → Bool, ∀ e ∈ inside g (block l i), z (g e).1 ≠ z (g e).2)
    (hcut : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      6 ≤ (border (Prod.map l l ∘ g) A).card)
    (m : ℕ) (hm : 0 < m) (hm' : ∀ i, (inside g (block l i)).card ≤ m) (r : V) :
    ∃ L : Fin (m * 2) × Fin 3 × Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (L i) r) / (12 * m) ≤
        (4 / 3 - 1 / (3 * m)) * objective c (graphPoint 4 g) -
          (m - 1 : ℝ) / (6 * m) * ∑ e ∈ changes g l, c (g e).1 (g e).2 := by
  have hg := (network_cuts hd hs hb hcut).1
  exact uniform_tours hg (block_onto hg hs hb)
    (fun i => (hs i).responds hg hloop (hb i) (hp i)) hcut m hm hm' r

#print axioms uniform_network

end
end RailBridge.SixBlock
