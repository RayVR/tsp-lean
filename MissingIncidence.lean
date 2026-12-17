import CliqueTrees

namespace FractionalCuts

open Finset CutObjectives

private theorem internalAcross_objective_mono {V : Type} [Fintype V]
    [DecidableEq V] {x : V → V → ℝ} (hx : SubtourFeasible x)
    (H : Finset V) {S T : Finset V} (hST : S ⊆ T) :
    objective (internalAcross H S) x ≤ objective (internalAcross H T) x := by
  unfold objective
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  have hcost : internalAcross H S u v ≤ internalAcross H T u v := by
    by_cases hmem : u ∈ S ∧ v ∈ S
    · simp [internalAcross, hmem, hST hmem.1, hST hmem.2]
    · have hn : 0 ≤ internalAcross H T u v := by
          by_cases ht : u ∈ T ∧ v ∈ T
          · simpa [internalAcross, ht] using delta_nonneg H u v
          · simp [internalAcross, ht]
      simpa [internalAcross, hmem] using hn
  exact mul_le_mul_of_nonneg_right hcost (hx.nonneg u v)

private theorem inter_sdiff_eq_of_disjoint {V : Type} [Fintype V] [DecidableEq V]
    {A H K : Finset V} (hdisj : Disjoint H K) :
    (A ∩ Hᶜ) ∩ K = A ∩ K := by
  ext v
  simp only [Finset.mem_inter, Finset.mem_compl, not_false_eq_true]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, fun hvH => Finset.disjoint_left.mp hdisj hvH h.2⟩, h.2⟩

theorem missing_bound {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (M : Finset (Finset V)) (A : Finset V)
    (hd : ∀ H ∈ M, ∀ K ∈ M, H ≠ K → Disjoint H K)
    (hp : A ≠ Finset.univ)
    (hb : (A ∩ (covered M)ᶜ).Nonempty)
    (hm : ∀ H ∈ M,
      (A ∩ H).Nonempty ∧ objective (internalAcross H A) x = 0) :
    2 * ((M.card : ℝ) + 1) ≤ cutWeight x A := by
  classical
  induction M using Finset.induction generalizing A with
  | empty =>
      have hA : A.Nonempty := by
        obtain ⟨v, hv⟩ := hb
        exact ⟨v, (Finset.mem_inter.mp hv).1⟩
      have hcut := hx.subtour A hA hp
      simpa using hcut
  | @insert H M hHM ih =>
      have hHA := hm H (Finset.mem_insert_self H M)
      have hsplit := two_mul_internal_objective hx.symm H A
      have hcut_eq : cutWeight x A =
          cutWeight x (A ∩ H) + cutWeight x (A ∩ Hᶜ) := by
        linarith [hHA.2]
      have hpart_proper : A ∩ H ≠ Finset.univ := by
        intro heq
        apply hp
        apply Finset.eq_univ_of_forall
        intro v
        have : v ∈ A ∩ H := by
          rw [heq]
          exact Finset.mem_univ v
        exact (Finset.mem_inter.mp this).1
      have hpart_cut : 2 ≤ cutWeight x (A ∩ H) :=
        hx.subtour (A ∩ H) hHA.1 hpart_proper
      have hd' : ∀ J ∈ M, ∀ K ∈ M, J ≠ K → Disjoint J K := by
        intro J hJ K hK
        exact hd J (Finset.mem_insert_of_mem hJ) K (Finset.mem_insert_of_mem hK)
      have hp' : A ∩ Hᶜ ≠ Finset.univ := by
        intro heq
        apply hp
        apply Finset.eq_univ_of_forall
        intro v
        have : v ∈ A ∩ Hᶜ := by
          rw [heq]
          exact Finset.mem_univ v
        exact (Finset.mem_inter.mp this).1
      have hb' : ((A ∩ Hᶜ) ∩ (covered M)ᶜ).Nonempty := by
        obtain ⟨v, hv⟩ := hb
        refine ⟨v, ?_⟩
        have hvA := (Finset.mem_inter.mp hv).1
        have hvC := (Finset.mem_inter.mp hv).2
        have hvNot : v ∉ covered (insert H M) := by simpa using hvC
        have hvH : v ∉ H := by
          intro hvh
          apply hvNot
          exact Finset.mem_biUnion.mpr ⟨H, Finset.mem_insert_self H M, hvh⟩
        have hvM : v ∉ covered M := by
          intro hvm
          apply hvNot
          obtain ⟨K, hKM, hvK⟩ := Finset.mem_biUnion.mp hvm
          exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_insert_of_mem hKM, hvK⟩
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨hvA, by simpa using hvH⟩, by simpa using hvM⟩
      have hm' : ∀ K ∈ M,
          ((A ∩ Hᶜ) ∩ K).Nonempty ∧
            objective (internalAcross K (A ∩ Hᶜ)) x = 0 := by
        intro K hK
        have hKH : Disjoint H K := hd H (Finset.mem_insert_self H M) K
          (Finset.mem_insert_of_mem hK) (by exact fun h => hHM (h.symm ▸ hK))
        have heq := inter_sdiff_eq_of_disjoint (A := A) hKH
        have hKA := hm K (Finset.mem_insert_of_mem hK)
        constructor
        · rw [heq]
          exact hKA.1
        · have hle := internalAcross_objective_mono hx K
            (S := A ∩ Hᶜ) (T := A) Finset.inter_subset_left
          have hn := internal_objective_nonneg hx K (A ∩ Hᶜ)
          linarith [hKA.2]
      have hrest := ih (A ∩ Hᶜ) hd' hp' hb' hm'
      rw [Finset.card_insert_of_not_mem hHM]
      rw [hcut_eq]
      norm_num at hrest ⊢
      linarith

#print axioms missing_bound

end FractionalCuts
