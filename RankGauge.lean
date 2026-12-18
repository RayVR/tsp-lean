import RankSolver

namespace TourDecomposition
open Finset TreeBalance

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "Graph" => Finset (V × V)
local notation "PortPair" => Finset V × Finset V
local notation "Test" => Finset V → PortPair → Bool

omit [Fintype V] in
private theorem rationalPrice_add_potentials (q : V → V → ℚ) (a b : V → ℚ)
    {G : Graph} (hG : partialCover G) :
    rationalPrice (fun i j => q i j + a i + b j) G =
      rationalPrice q G + ∑ i ∈ sources G, a i + ∑ j ∈ targets G, b j := by
  have hs : ∑ e ∈ G, a e.1 = ∑ i ∈ sources G, a i := by
    unfold sources
    rw [sum_image]
    exact hG.1
  have ht : ∑ e ∈ G, b e.2 = ∑ j ∈ targets G, b j := by
    unfold targets
    rw [sum_image]
    exact hG.2
  simp only [rationalPrice, sum_add_distrib]
  rw [hs,ht]

private theorem rankCandidates_partialCover {r : V} {pass : Test} {C : Finset V}
    {R : Finset Graph} {G : Graph} (hG : G ∈ rankCandidates r pass C R) : partialCover G := by
  have h := (mem_filter.mp hG).2
  simp only [Bool.and_eq_true, coverTest_eq_true, and_assoc] at h
  exact h.1

omit [Fintype V] in
private theorem same_ports_sources_targets {C : Finset V} {G J : Graph}
    (h : ports C G = ports C J) : sources G = sources J ∧ targets G = targets J := by
  constructor
  · rw [sources_eq C G, sources_eq C J, h]
  · rw [targets_eq C G, targets_eq C J, h]

omit [Fintype V] in
private theorem rankLE_gauge_iff (q : V → V → ℚ) (a b : V → ℚ)
    {C : Finset V} {G J : Graph} (hG : partialCover G) (hJ : partialCover J)
    (hp : ports C G = ports C J) :
    rankLE (fun i j => q i j + a i + b j) G J ↔ rankLE q G J := by
  obtain ⟨hs,ht⟩ := same_ports_sources_targets hp
  have hGp := rationalPrice_add_potentials q a b hG
  have hJp := rationalPrice_add_potentials q a b hJ
  rw [hs,ht] at hGp
  unfold rankLE rankKey
  simp only [Prod.Lex.toLex_le_toLex]
  rw [hGp,hJp]
  constructor <;> intro h
  · rcases h with h | ⟨h,hT⟩
    · left
      linarith
    · right
      constructor
      · linarith
      · exact hT
  · rcases h with h | ⟨h,hT⟩
    · left
      linarith
    · right
      constructor
      · linarith
      · exact hT

private theorem rankGroup_gauge (q : V → V → ℚ) (a b : V → ℚ)
    (r : V) (pass : Test) (C : Finset V) (R : Finset Graph) (p : PortPair) :
    rankGroup (fun i j => q i j + a i + b j) r C
        (rankCandidates r pass C R) p =
      rankGroup q r C (rankCandidates r pass C R) p := by
  classical
  let S := rankCandidates r pass C R
  let group := S.filter fun G => ports C G = p
  let q' := fun i j => q i j + a i + b j
  have hrel {G J : Graph} (hG : G ∈ group) (hJ : J ∈ group) :
      rankLE q' G J ↔ rankLE q G J := by
    have hGS := (mem_filter.mp hG).1
    have hJS := (mem_filter.mp hJ).1
    apply rankLE_gauge_iff q a b (rankCandidates_partialCover hGS)
      (rankCandidates_partialCover hJS)
    rw [(mem_filter.mp hG).2, (mem_filter.mp hJ).2]
  have hsort : group.sort (rankLE q') = group.sort (rankLE q) := by
    apply List.eq_of_perm_of_sorted (r := rankLE q)
    · rw [← Multiset.coe_eq_coe]
      simp
    · unfold List.Sorted
      rw [List.pairwise_iff_get]
      intro i j hij
      apply (hrel ((Finset.mem_sort (rankLE q')).mp (List.get_mem _ i))
        ((Finset.mem_sort (rankLE q')).mp (List.get_mem _ j))).mp
      exact (Finset.sort_sorted (rankLE q') group).rel_get_of_lt hij
    · exact Finset.sort_sorted (rankLE q) group
  unfold rankGroup
  change (BinaryBasis.selectBoundaryRepresentatives (boundaryVertices (rankBoundary r p))
      ⟨r, mem_insert_self r _⟩ (boundaryGraph (rankBoundary r p))
      (group.sort (rankLE q'))).toFinset = _
  rw [hsort]

private theorem rankRetain_gauge (q : V → V → ℚ) (a b : V → ℚ)
    (r : V) (pass : Test) (C : Finset V) (R : Finset Graph) :
    rankRetain (fun i j => q i j + a i + b j) r pass C R = rankRetain q r pass C R := by
  classical
  unfold rankRetain
  dsimp only
  apply biUnion_congr rfl
  intro p hp
  exact rankGroup_gauge q a b r pass C R p

theorem rankRunTable_add_potentials (q : V → V → ℚ) (a b : V → ℚ)
    (r : V) (pass : Test) (t : BinTree V) :
    rankRunTable (fun i j => q i j + a i + b j) r pass t = rankRunTable q r pass t := by
  induction t with
  | leaf v =>
      rw [rankRunTable, rankRunTable, rankRetain_gauge]
  | node l t hl ht =>
      rw [rankRunTable, rankRunTable, hl, ht, rankRetain_gauge]

private theorem rankRunTable_partialCover (q : V → V → ℚ) (r : V) (pass : Test)
    (t : BinTree V) {G : Graph} (hG : G ∈ rankRunTable q r pass t) : partialCover G := by
  let A : Finset V → Finset PortPair := fun C => univ.filter fun p => pass C p = true
  have hp : ∀ C p, pass C p = true ↔ p ∈ A C := by
    intro C p
    simp [A]
  exact rankRunTable_valid q r pass A hp hG

private theorem rankRootCovers_gauge (q : V → V → ℚ) (a b : V → ℚ)
    (r : V) (pass : Test) (t : BinTree V) :
    rankRootCovers (fun i j => q i j + a i + b j) r pass t =
      rankRootCovers q r pass t := by
  unfold rankRootCovers
  rw [rankRunTable_add_potentials]

private theorem root_price_add_potentials (q : V → V → ℚ) (a b : V → ℚ)
    (r : V) (pass : Test) (t : BinTree V) {G : Graph}
    (hG : G ∈ rankRootCovers q r pass t) :
    rationalPrice (fun i j => q i j + a i + b j) G =
      rationalPrice q G + ∑ i, a i + ∑ j, b j := by
  obtain ⟨hRun,hs,ht,_⟩ := mem_filter.mp hG
  rw [rationalPrice_add_potentials q a b (rankRunTable_partialCover q r pass t hRun),hs,ht]

private theorem rankBestArcs_gauge (q : V → V → ℚ) (a b : V → ℚ)
    (r : V) (pass : Test) (t : BinTree V) :
    rankBestArcs (fun i j => q i j + a i + b j) r pass t =
      rankBestArcs q r pass t := by
  classical
  let R := rankRootCovers q r pass t
  let q' := fun i j => q i j + a i + b j
  have hcost {G J : Graph} (hG : G ∈ R) (hJ : J ∈ R) :
      rationalPrice q' G ≤ rationalPrice q' J ↔ rationalPrice q G ≤ rationalPrice q J := by
    rw [root_price_add_potentials q a b r pass t hG,
      root_price_add_potentials q a b r pass t hJ]
    constructor <;> intro h <;> linarith
  have heq {G J : Graph} (hG : G ∈ R) (hJ : J ∈ R) :
      rationalPrice q' G = rationalPrice q' J ↔ rationalPrice q G = rationalPrice q J := by
    rw [root_price_add_potentials q a b r pass t hG,
      root_price_add_potentials q a b r pass t hJ]
    constructor <;> intro h <;> linarith
  unfold rankBestArcs
  rw [rankRootCovers_gauge q a b r pass t]
  congr 1
  ext G
  simp only [mem_arcSelect]
  constructor
  · rintro ⟨hG,h⟩
    refine ⟨hG,?_⟩
    intro J hJ _
    obtain ⟨hc,ht⟩ := h J hJ True.intro
    exact ⟨(hcost hG hJ).mp hc,fun he => ht ((heq hG hJ).mpr he)⟩
  · rintro ⟨hG,h⟩
    refine ⟨hG,?_⟩
    intro J hJ _
    obtain ⟨hc,ht⟩ := h J hJ True.intro
    exact ⟨(hcost hG hJ).mpr hc,fun he => ht ((heq hG hJ).mp he)⟩

/-- Source and target potentials do not change the executable rank solver. -/
theorem rankSolve_add_potentials (q : V → V → ℚ) (a b : V → ℚ)
    (r : V) (pass : Test) (t : BinTree V) :
    rankSolve (fun i j => q i j + a i + b j) r pass t = rankSolve q r pass t := by
  unfold rankSolve
  rw [rankBestArcs_gauge q a b r pass t]

#print axioms rankRunTable_add_potentials
#print axioms rankSolve_add_potentials

end TourDecomposition
