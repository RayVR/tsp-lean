import SixBlocks.Junctions

/-!
# Twelve tours with new cities on pairs of outgoing links

The list saves one sixth of the cost on every unchanged link.
Each block with k choices can also save on k minus six internal edges.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank FractionalCuts TSPRealTours

variable {B D K : Type} [Fintype B] [Fintype D] [Fintype K] {W F : B → Type}
    [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]
    {a : B × Hub ≃ (D ⊕ K × Bool) × Bool} {d : ∀ i, F i → W i × W i} {t : ∀ i, Hub → W i}
    {k m : B → ℕ} {T : ∀ i, Fin (m i) → Fin 3 → F i}

variable [DecidableEq B] [DecidableEq D] [DecidableEq K] [∀ i, DecidableEq (F i)]
variable [Nontrivial B] [∀ i, DecidableEq (W i)]

/-- Use any collection of disjoint pairs of links with a common tail in each pair.
The graph can contain a different block at each vertex of the quotient. -/
theorem junction_tours (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (ho : ∀ v, (univ.filter fun e => (baseSix a e).1 = v).card = 3)
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hp : ∀ u, (baseSix a (.inr (u,false))).1 = (baseSix a (.inr (u,true))).1)
    (hl : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (hc : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, 6 + (P i).card ≤ k i) :
    let g := junctions a d t
    SubtourFeasible (graphPoint 4 g) ∧
    ∀ r, ∃ L : Fin 6 × Bool → List (Sigma W ⊕ K), (∀ i, IsTour r (L i)) ∧
      ∀ c : (Sigma W ⊕ K) → (Sigma W ⊕ K) → ℝ,
      (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      let w e := c (g e).1 (g e).2
      (∑ i, pathCost c r (L i) r) / 12 ≤ 4/3 * objective c (graphPoint 4 g) -
        ((∑ i, ∑ e ∈ P i, w (.inl (.inl ⟨i,e⟩))) + ∑ e, w (.inl (.inr e))) / 6 := by
  intro g
  obtain ⟨x,hx,hs,ha⟩ := separate_exits hd ho h6
  obtain ⟨p,Z,h,hD,hP,_⟩ := junction_rows hx hs (fun u => ha _ _ (by simp) (hp u)) hc P hk
  refine ⟨repaired_feasible h.even h.connected h.once (by simp)
    (junctions_loopless hd hl t) (junctions_regular a hr),fun r => ?_⟩
  letI : Nontrivial (Sigma W ⊕ K) := by
    obtain ⟨i,j,hij⟩ := exists_pair_ne B
    exact ⟨⟨.inl ⟨i,t i (false,0)⟩,.inl ⟨j,t j (false,0)⟩,
      fun h => hij (congrArg Sigma.fst (Sum.inl.inj h))⟩⟩
  let R := (univ.sigma P).disjSum (univ : Finset D)
  obtain ⟨L,hL,hw⟩ := h.tours (by decide) (R.image Sum.inl) (by
    intro e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    rcases mem_disjSum.mp hu with ⟨⟨i,e⟩,h',rfl⟩|⟨e,_,rfl⟩
    · exact hP i e (mem_sigma.mp h').2
    exact hD e) r
  refine ⟨L,hL,fun c cs cz cn ct => ?_⟩
  have hh := hw c cs cz cn ct
  unfold R at hh
  rw [sum_image Sum.inl_injective.injOn,sum_disj_sum,sum_sigma] at hh
  dsimp only [g]
  norm_num at hh
  linarith only [hh]

#print axioms junction_tours

end
end RailBridge.SixBlock
