import RailFold.Chain
import UnionCuts

/-!
# Simultaneous straightening of tight chains

Straightening one block changes no edge between cities outside that block.
Thus, it preserves each suffix cut of another block and each full block cut.
-/

open scoped BigOperators

namespace RailFold

open Finset FractionalCuts RailBridge
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x y : V → V → ℝ} {n : ℕ} {p : Fin (n + 1) ↪ V}

/-- Straightening preserves a cut that does not meet the straightened path. -/
lemma Straightens.cutWeight_eq_of_disjoint
    (hx : SubtourFeasible x) (hy : SubtourFeasible y)
    (h : Straightens p x y) (A : Finset V) (hA : Disjoint A (cities p)) :
    cutWeight y A = cutWeight x A := by
  rw [cutWeight_eq_two_mul_card_sub hy.row_sum,
    cutWeight_eq_two_mul_card_sub hx.row_sum]
  congr 1
  unfold crossWeight
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  have hu' : u ∉ cities p := fun hmem => Finset.disjoint_left.mp hA hu hmem
  have hv' : v ∉ cities p := fun hmem => Finset.disjoint_left.mp hA hv hmem
  exact (h.2 u hu').1 v hv'

/-- Straightening preserves a cut that contains the full straightened path. -/
lemma Straightens.cutWeight_eq_of_subset
    (hx : SubtourFeasible x) (hy : SubtourFeasible y)
    (h : Straightens p x y) (A : Finset V) (hA : cities p ⊆ A) :
    cutWeight y A = cutWeight x A := by
  rw [← cutWeight_compl hy.symm A, ← cutWeight_compl hx.symm A]
  exact h.cutWeight_eq_of_disjoint hx hy Aᶜ (by
    refine Finset.disjoint_left.mpr fun u huA huP => ?_
    exact (Finset.mem_compl.mp huA) (hA huP))

section Blocks

variable {I : Type} [Fintype I] [DecidableEq I]
variable (L : I → ℕ)

abbrev BlockCity := Σ i, Fin (L i + 1)

/-- The ordered path through one block. -/
def blockPath (i : I) : Fin (L i + 1) ↪ BlockCity L :=
  Function.Embedding.sigmaMk (β := fun i : I => Fin (L i + 1)) i

lemma cities_blockPath (i : I) :
    cities (blockPath L i) = TightChain.armUnion (fun i => Fin (L i + 1)) {i} := by
  ext v
  simp [cities, blockPath, TightChain.armUnion]
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    rcases v with ⟨k, q⟩
    simp only at h
    subst k
    exact ⟨q, rfl⟩

private def suffix (i : I) (j : Fin (L i + 1)) : Finset (BlockCity L) :=
  (univ.filter fun k => j ≤ k).image (blockPath L i)

private lemma suffix_disjoint (i k : I) (hik : i ≠ k) (j : Fin (L i + 1)) :
    Disjoint (suffix L i j) (cities (blockPath L k)) := by
  refine Finset.disjoint_left.mpr fun v hvS hvK => ?_
  rw [cities_blockPath] at hvK
  have hvki : v.1 = i := by
    unfold suffix at hvS
    rcases Finset.mem_image.mp hvS with ⟨w, _, rfl⟩
    simp [blockPath]
  have hvkk : v.1 = k := by
    simpa [TightChain.armUnion] using hvK
  exact hik (hvki.symm.trans hvkk)

private lemma armUnion_respects (i : I) (S : Finset I) :
    cities (blockPath L i) ⊆ TightChain.armUnion (fun i => Fin (L i + 1)) S ∨
      Disjoint (TightChain.armUnion (fun i => Fin (L i + 1)) S)
        (cities (blockPath L i)) := by
  by_cases hi : i ∈ S
  · left
    intro v hv
    rw [cities_blockPath] at hv
    have hvi : v.1 = i := by simpa [TightChain.armUnion] using hv
    simpa [TightChain.armUnion, hvi] using hi
  · right
    refine Finset.disjoint_left.mpr fun v hvS hvP => ?_
    rw [cities_blockPath] at hvP
    have hvi : v.1 = i := by simpa [TightChain.armUnion] using hvP
    have hvIn : v.1 ∈ S := by simpa [TightChain.armUnion] using hvS
    exact hi (hvi ▸ hvIn)

omit [Fintype I] in
private lemma other_block_off {i k : I} (hki : k ≠ i) (q : Fin (L k + 1)) :
    (⟨k, q⟩ : BlockCity L) ∉ cities (blockPath L i) := by
  rw [eq_cities]
  rintro ⟨a, ha⟩
  have h := congrArg Sigma.fst ha
  simp [blockPath] at h
  exact hki h

private def Processed (x y : BlockCity L → BlockCity L → ℝ) (R : Finset I) : Prop :=
  Transfer x y ∧
  (∀ i ∈ R, ∀ k : Fin (L i),
    y ⟨i, k.castSucc⟩ ⟨i, k.succ⟩ = 1) ∧
  (∀ i ∉ R, ∀ j : Fin (L i + 1),
    cutWeight y (suffix L i j) = cutWeight x (suffix L i j)) ∧
  (∀ S : Finset I,
    cutWeight y (TightChain.armUnion (fun i => Fin (L i + 1)) S) =
      cutWeight x (TightChain.armUnion (fun i => Fin (L i + 1)) S))

private lemma process_insert
    {x y : BlockCity L → BlockCity L → ℝ} {R : Finset I} {i : I}
    (htx : ∀ i (j : Fin (L i + 1)), cutWeight x (suffix L i j) = 2)
    (hi : i ∉ R) (h : Processed L x y R) :
    ∃ z, Processed L x z (insert i R) := by
  rcases h with ⟨hxy, hstep, hsuffix, hunion⟩
  by_cases hLi : L i = 0
  · refine ⟨y, hxy, ?_, ?_, hunion⟩
    · intro k hk q
      rw [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · exfalso
        have q0 : Fin 0 := Fin.cast (by omega) q
        exact Fin.elim0 q0
      · exact hstep k hk q
    · intro k hk
      exact hsuffix k (fun hkR => hk (Finset.mem_insert_of_mem hkR))
  · have hpos : 0 < L i := Nat.pos_of_ne_zero hLi
    have ht : ∀ j, cutWeight y
        ((univ.filter fun k => j ≤ k).image (blockPath L i)) = 2 := by
      intro j
      simpa [suffix, blockPath] using (hsuffix i hi j).trans (htx i j)
    obtain ⟨z, hyz, hz⟩ := tight_chain hxy.feasible hpos ht
    refine ⟨z, hxy.trans hyz, ?_, ?_, ?_⟩
    · intro k hk q
      rw [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · simpa [blockPath] using hz.1 q
      · have hki : k ≠ i := fun hEq => hi (hEq ▸ hk)
        exact ((hz.2 _ (other_block_off L hki q.castSucc)).1 _
          (other_block_off L hki q.succ)).trans (hstep k hk q)
    · intro k hk j
      have hki : k ≠ i := by
        intro hEq
        exact hk (hEq ▸ Finset.mem_insert_self i R)
      have hkR : k ∉ R := fun hkR => hk (Finset.mem_insert_of_mem hkR)
      exact (hz.cutWeight_eq_of_disjoint hxy.feasible hyz.feasible _
        (suffix_disjoint L k i hki j)).trans (hsuffix k hkR j)
    · intro S
      rcases armUnion_respects L i S with hsub | hdisj
      · exact (hz.cutWeight_eq_of_subset hxy.feasible hyz.feasible _ hsub).trans (hunion S)
      · exact (hz.cutWeight_eq_of_disjoint hxy.feasible hyz.feasible _ hdisj).trans (hunion S)

/-- The path changes preserve each cut on a union of blocks. -/
theorem fold_blocks
    (x : BlockCity L → BlockCity L → ℝ) (hx : SubtourFeasible x)
    (ht : ∀ i (j : Fin (L i + 1)),
      cutWeight x ((univ.filter fun k => j ≤ k).image
        (@Sigma.mk I (fun i : I => Fin (L i + 1)) i)) = 2) :
    ∃ y, Transfer x y ∧
      (∀ i (k : Fin (L i)), y ⟨i, k.castSucc⟩ ⟨i, k.succ⟩ = 1) ∧
      ∀ S : Finset I,
        cutWeight y (TightChain.armUnion (fun i => Fin (L i + 1)) S) =
          cutWeight x (TightChain.armUnion (fun i => Fin (L i + 1)) S) := by
  have htx : ∀ i (j : Fin (L i + 1)), cutWeight x (suffix L i j) = 2 := by
    intro i j
    simpa [suffix, blockPath] using ht i j
  have all_processed : ∀ R : Finset I, ∃ y, Processed L x y R := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
        exact ⟨x, Transfer.refl hx, by simp, by simp, fun _ => rfl⟩
    | @insert i R hi ih =>
        obtain ⟨y, hy⟩ := ih
        exact process_insert L htx hi hy
  obtain ⟨y, hy, hsteps, _, hunion⟩ := all_processed univ
  exact ⟨y, hy, fun i => hsteps i (mem_univ i), hunion⟩

end Blocks

end
end RailFold

#print axioms RailFold.fold_blocks
