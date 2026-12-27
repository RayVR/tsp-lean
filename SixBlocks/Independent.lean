import SixBlocks.PairTours
import SixBlocks.Terminals

/-!
# Tours when the cities outside the blocks are independent

No quotient or pairing with a cut guarantee is necessary as input.
The split of each outside city changes only the indices of the four
incident edges in the final graph.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank CycleMixture FractionalCuts TSPRealTours

variable {B D K : Type} [Fintype B] [Fintype D] [Fintype K]
    [DecidableEq B] [DecidableEq D] [DecidableEq K]
    {a : B × Hub ≃ (D ⊕ K × Bool) × Bool}
    {W F : B → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (F i)]
    {d : ∀ i, F i → W i × W i} {t : ∀ i, Hub → W i}
    {k m : B → ℕ} {T : ∀ i, Fin (m i) → Fin 3 → F i}

omit [Fintype B] [Fintype D] [Fintype K] [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]
  [DecidableEq B] [DecidableEq D] [DecidableEq K]
  [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (F i)] in
theorem rewire (a : B × Hub ≃ (D ⊕ K × Bool) × Bool) (s : K → Bool)
    (d : ∀ i, F i → W i × W i) (t : ∀ i, Hub → W i) :
    junctions (reroute_links a s) d t =
      junctions a d t ∘ Equiv.sumCongr (Equiv.refl _) (ends_perm s) := by
  funext e
  rcases e with (⟨i,u⟩|e)|⟨⟨i,z⟩,_|_⟩ <;> rfl

omit [∀ i, Fintype (W i)] [DecidableEq D] [∀ i, DecidableEq (F i)] in
theorem point_rewire (a : B × Hub ≃ (D ⊕ K × Bool) × Bool) (s : K → Bool)
    (d : ∀ i, F i → W i × W i) (t : ∀ i, Hub → W i) :
    graphPoint 4 (junctions (reroute_links a s) d t) = graphPoint 4 (junctions a d t) := by
  funext i j
  rw [rewire,graphPoint,graphPoint]
  exact congrArg (fun w : ℝ => 2 / (4 : ℕ) * w)
    (Equiv.sum_comp (Equiv.sumCongr (Equiv.refl (Sigma F ⊕ D)) (ends_perm s))
      (fun e => edgeInd (junctions a d t e).1 (junctions a d t e).2 i j))

/-- The blocks can differ. The remaining cities form an independent set.
Each cut with two or more vertices on each side has six or more edges. -/
theorem independent_tours [Nontrivial B]
    (hs : SixCuts (junctions a d t))
    (hl : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (hc : ∀ i, Choices (d i) (t i) (k i) (T i)) (hk : ∀ i, 8 ≤ k i) :
    let g := junctions a d t
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ s : K → Bool, let H := baseSix (reroute_links a s)
    ∀ r, ∃ L : Samples H × Bool → List (Sigma W ⊕ K), (∀ i, IsTour r (L i)) ∧
      ∀ c : (Sigma W ⊕ K) → (Sigma W ⊕ K) → ℝ,
      (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      let w e := c (g e).1 (g e).2
      (∑ i, pathCost c r (L i) r) / (48 * (allCycles H).card) ≤
        4/3 * objective c (graphPoint 4 g) - (∑ u, w (.inl (.inl u))) / 96 -
          (∑ e, w (.inl (.inr e))) / 12 := by
  have hF (i) : Nonempty (F i) := by
    obtain ⟨_,e,_⟩ := hc i (selectPair 0) ⟨true,by decide +kernel⟩
    exact ⟨e ⟨0,by have := hk i; omega⟩⟩
  obtain ⟨s,h6⟩ := cut_links hs hl hF
  obtain ⟨hf,h⟩ := pair_tours (distinct_ports h6) h6 hr hc hk hl
  rw [point_rewire] at hf
  refine ⟨hf,s,?_⟩
  intro H r
  obtain ⟨L,hL,hcL⟩ := h r
  refine ⟨L,hL,fun c cs cz cn ct => ?_⟩
  have h' := hcL c cs cz cn ct
  dsimp only at h'
  rw [point_rewire] at h'
  exact h'

#print axioms rewire
#print axioms point_rewire
#print axioms independent_tours

end
end RailBridge.SixBlock
