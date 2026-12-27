import SixBlocks.PairCycles

/-!
# Tours with shared cities on arbitrary pairs of links

Pair any disjoint sets of two links and add a new city at each pair.
Each internal edge and each unchanged link has a positive reserve.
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

private theorem saved_mean {N : ℕ} (hn : 0 < N) {A D J C : ℝ} (hw : 0 ≤ A)
    (h : C ≤ ↑(24 * N + 2 * (15 * N / 4) : ℕ) * A +
      ↑(24 * N + 2 * (2 * N) : ℕ) * D + ↑(24 * N + 2 * (4 * N) : ℕ) * J) :
    C / (48 * N) ≤ 4/3 * (2 / (4 : ℕ) * (A + D + J)) - A / 96 - D / 12 := by
  push_cast at h
  have hi : (2 : ℝ) * ↑(15 * N / 4 : ℕ) ≤ 15 * N / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show 2 * (15 * N / 4) * 2 ≤ 15 * N by omega)
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  norm_num only [Nat.cast_ofNat]
  linarith only [h,mul_le_mul_of_nonneg_right hi hw]

/-- Each link belongs to at most one pair. There is no condition on its ends.
Use the same list for every symmetric metric. -/
theorem pair_tours [Nontrivial B] (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (hc : ∀ i, Choices (d i) (t i) (k i) (T i)) (hk : ∀ i, 8 ≤ k i)
    (hl : ∀ i e, (d i e).1 ≠ (d i e).2) :
    let N := (allCycles (baseSix a)).card
    let g := junctions a d t
    SubtourFeasible (graphPoint 4 g) ∧
    ∀ r, ∃ L : Samples (baseSix a) × Bool → List (Sigma W ⊕ K), (∀ i, IsTour r (L i)) ∧
      ∀ c : (Sigma W ⊕ K) → (Sigma W ⊕ K) → ℝ,
      (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      let w e := c (g e).1 (g e).2
      (∑ i, pathCost c r (L i) r) / (48 * N) ≤ 4/3 * objective c (graphPoint 4 g) -
        (∑ u, w (.inl (.inl u))) / 96 - (∑ e, w (.inl (.inr e))) / 12 := by
  intro N g
  have hn : 0 < N := card_allCycles_pos _
  obtain ⟨p,Z,he,hcZ,hZ⟩ := pair_cycles hd h6 hr hc hk
  have hb (e) : copies Z e ≤ 4 * N := by
    refine (hZ e).trans ?_
    rcases e with (u|e)|u <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega
  have hs : Fintype.card (Samples (baseSix a)) = 24 * N := samples_card _
  refine ⟨repaired_feasible he hcZ hb (by omega)
    (junctions_loopless hd hl t) (junctions_regular a hr),fun r => ?_⟩
  letI : Nontrivial (Sigma W ⊕ K) := by
    obtain ⟨i,j,hij⟩ := exists_pair_ne B
    exact ⟨⟨.inl ⟨i,t i (false,0)⟩,.inl ⟨j,t j (false,0)⟩,
      fun h => hij (congrArg Sigma.fst (Sum.inl.inj h))⟩⟩
  let S (j : Samples (baseSix a) × Bool) := color (p j.1) j.2
  let b (e : (Sigma F ⊕ D) ⊕ (K × Bool) × Bool) :=
    24 * N + 2 * Sum.elim (Sum.elim (fun _ => 15 * N / 4) (fun _ => 2 * N)) (fun _ => 4 * N) e
  have hcap (e) : copies S e + 2 * copies Z e ≤ b e := by
    rw [show copies S e = 24 * N from (pair_count p e).trans hs]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hZ e)) _
  obtain ⟨v,hv⟩ := card_pos.mp hn
  let j : Samples (baseSix a) := (⟨v,hv⟩,0,0,false)
  have ha : Connected g univ := connected_mono (hcZ (j,true)) (subset_univ _)
  obtain ⟨h₁,h₂⟩ := (repair_iff (S := S) (b := b) ha).mpr ⟨Z,hcZ,hcap⟩
  obtain ⟨L,hL,hcost⟩ := repair_tours (S := S) (b := b) r ha (fun i => he i.1 i.2) h₁ h₂
  refine ⟨L,hL,fun c cs cz cn ct => ?_⟩
  let w (e) := c (g e).1 (g e).2
  have hw : 0 ≤ ∑ u, w (.inl (.inl u)) := sum_nonneg fun _ _ => cn _ _
  have h := hcost c cs cz cn ct
  change (∑ i, pathCost c r (L i) r) ≤ ∑ e, (b e : ℝ) * w e at h
  simp only [Fintype.sum_sum_type,b,Sum.elim_inl,Sum.elim_inr,← mul_sum] at h
  rw [graphPoint_cost _ _ _ cs]
  change (∑ i, pathCost c r (L i) r) / (48 * N) ≤ 4/3 *
    (2 / (4 : ℕ) * ∑ e, w e) - (∑ u, w (.inl (.inl u))) / 96 -
      (∑ e, w (.inl (.inr e))) / 12
  simp only [Fintype.sum_sum_type]
  exact saved_mean hn hw h

#print axioms pair_tours

end
end RailBridge.SixBlock
