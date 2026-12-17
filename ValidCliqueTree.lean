import MissingIncidence
import CliqueParity
import CliqueSizes
import CutObjectives

namespace FractionalCuts

open Finset

private theorem card_filter_real {V : Type} [Fintype V]
    (S : Finset V) (p : V → Prop) [DecidablePred p] :
    ((S.filter p).card : ℝ) = ∑ v ∈ S, if p v then 1 else 0 := by
  rw [Finset.sum_boole]

theorem CliqueTree.valid {V : Type} [Fintype V] [DecidableEq V]
    {F G : Finset (Finset V)} {x : V → V → ℝ}
    (h : CliqueTree F G) (hx : SubtourFeasible x)
    (he : ∀ S, ∃ k : ℕ, cutWeight x S = 2 * (k : ℝ)) :
    3 * (G.card : ℝ) + 2 * F.card - 1 ≤
      (∑ H ∈ F, cutWeight x H) + ∑ A ∈ G, cutWeight x A := by
  classical
  let D : ℝ := ∑ H ∈ F, ((G.filter (missing x H)).card : ℝ)
  have hhandles :
      (∑ H ∈ F, (((hits G H).card : ℝ) + 1)) ≤
        (∑ H ∈ F, cutWeight x H) + 2 * D := by
    calc
      _ ≤ ∑ H ∈ F,
          (cutWeight x H + 2 * ((G.filter (missing x H)).card : ℝ)) := by
        apply Finset.sum_le_sum
        intro H hHF
        exact handle_parity hx he H G h.disjointT (h.degree H hHF).2
      _ = _ := by
        simp [D, Finset.sum_add_distrib, Finset.mul_sum]
  have hsize :
      (∑ H ∈ F, (((hits G H).card : ℝ) + 1)) =
        2 * (F.card : ℝ) + (G.card : ℝ) - 1 := by
    have hs := congrArg (fun n : ℕ => (n : ℝ)) h.size
    push_cast at hs
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul] at hs ⊢
    linarith
  have hdouble :
      (∑ A ∈ G, ((F.filter fun H => missing x H A).card : ℝ)) = D := by
    unfold D
    simp_rw [card_filter_real]
    rw [Finset.sum_comm]
  have hteeth :
      2 * (D + (G.card : ℝ)) ≤ ∑ A ∈ G, cutWeight x A := by
    calc
      _ = ∑ A ∈ G,
          2 * (((F.filter fun H => missing x H A).card : ℝ) + 1) := by
        have hsum : (∑ A ∈ G,
            (((F.filter fun H => missing x H A).card : ℝ) + 1)) =
            D + (G.card : ℝ) := by
          rw [Finset.sum_add_distrib, hdouble]
          simp
        rw [← Finset.mul_sum, hsum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro A hAG
        let M := F.filter fun H => missing x H A
        apply missing_bound hx M A
        · intro H hHM K hKM hne
          exact h.disjointH H (Finset.mem_of_mem_filter H hHM) K
            (Finset.mem_of_mem_filter K hKM) hne
        · have hc := (h.tooth_sizes A hAG).2
          exact fun heq => by simp [heq] at hc
        · obtain ⟨v, hv⟩ := h.outer A hAG
          refine ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, ?_⟩⟩
          rw [Finset.mem_compl]
          intro hvM
          obtain ⟨H, hHM, hvH⟩ := Finset.mem_biUnion.mp hvM
          have hvNotF : v ∉ covered F := by simpa using (Finset.mem_inter.mp hv).2
          exact hvNotF (Finset.mem_biUnion.mpr
            ⟨H, Finset.mem_of_mem_filter H hHM, hvH⟩)
        · intro H hHM
          have hmiss := (Finset.mem_filter.mp hHM).2
          unfold missing at hmiss
          constructor
          · rw [Finset.inter_comm]
            exact hmiss.1
          · exact hmiss.2
  rw [hsize] at hhandles
  linarith

theorem CliqueTree.valid_tour {V : Type} [Fintype V] [DecidableEq V]
    [Nontrivial V] {F G : Finset (Finset V)} (h : CliqueTree F G)
    {r : V} {l : List V} (ht : TSPRealTours.IsTour r l) :
    3 * (G.card : ℝ) + 2 * F.card - 1 ≤
      (∑ H ∈ F,
        (SelectedCutTours.crossing (fun v => decide (v ∈ H)) r l r : ℝ)) +
      ∑ A ∈ G,
        (SelectedCutTours.crossing (fun v => decide (v ∈ A)) r l r : ℝ) := by
  obtain ⟨x, hx, hcuts, _⟩ := CutObjectives.tour_point ht
  have he : ∀ S, ∃ k : ℕ, cutWeight x S = 2 * (k : ℝ) := by
    intro S
    refine ⟨SelectedCutTours.up (fun v => decide (v ∈ S)) r l r, ?_⟩
    rw [hcuts S, SelectedCutTours.closed_crossing]
    norm_cast
  have hv := h.valid hx he
  simpa only [hcuts] using hv

#print axioms CliqueTree.valid
#print axioms CliqueTree.valid_tour

end FractionalCuts
