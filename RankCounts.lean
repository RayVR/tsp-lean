import GlobalPorts

namespace TourDecomposition

open Finset TreeBalance

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "Graph" => Finset (V × V)
local notation "PortPair" => Finset V × Finset V
local notation "Test" => Finset V → PortPair → Bool

/-- Count all child-table pairs that the rank solver examines. -/
def rankCandidateCount (q : V → V → ℚ) (r : V) (pass : Test) : BinTree V → ℕ
  | .leaf _ => (Fintype.card V + 1)^2
  | .node s t => rankCandidateCount q r pass s + rankCandidateCount q r pass t +
      (rankRunTable q r pass s).card * (rankRunTable q r pass t).card

/-- Count the leaf trials and the internal joins independently. -/
theorem rankCandidateCount_le (q : V → V → ℚ) (r : V) (pass : Test)
    (M : ℕ) (hM : ∀ s, (rankRunTable q r pass s).card ≤ M)
    (t : BinTree V) (hd : t.DisjointSubtrees) :
    rankCandidateCount q r pass t ≤
      t.leaves.card * (Fintype.card V + 1)^2 + (t.leaves.card - 1) * M^2 := by
  induction t with
  | leaf v => simp [rankCandidateCount, BinTree.leaves]
  | node s t ihs iht =>
      obtain ⟨hdis, hs, ht⟩ := hd
      have hcard : (s.leaves ∪ t.leaves).card = s.leaves.card + t.leaves.card :=
        card_union_of_disjoint hdis
      have hpred : (s.leaves ∪ t.leaves).card - 1 =
          (s.leaves.card - 1) + (t.leaves.card - 1) + 1 := by
        rw [hcard]
        have hspos := card_pos.mpr s.leaves_nonempty
        have htpos := card_pos.mpr t.leaves_nonempty
        omega
      rw [hcard] at hpred
      rw [rankCandidateCount, BinTree.leaves, hcard, hpred, add_mul, add_mul]
      calc
        rankCandidateCount q r pass s + rankCandidateCount q r pass t +
            (rankRunTable q r pass s).card * (rankRunTable q r pass t).card
          ≤ (s.leaves.card * (Fintype.card V + 1) ^ 2 +
                (s.leaves.card - 1) * M ^ 2) +
              (t.leaves.card * (Fintype.card V + 1) ^ 2 +
                (t.leaves.card - 1) * M ^ 2) + M * M := by
              exact Nat.add_le_add (Nat.add_le_add (ihs hs) (iht ht))
                (Nat.mul_le_mul (hM s) (hM t))
        _ = s.leaves.card * (Fintype.card V + 1) ^ 2 +
              t.leaves.card * (Fintype.card V + 1) ^ 2 +
              ((s.leaves.card - 1) * M ^ 2 + (t.leaves.card - 1) * M ^ 2 + M ^ 2) := by
              rw [sq M]
              omega
        _ = s.leaves.card * (Fintype.card V + 1) ^ 2 +
              t.leaves.card * (Fintype.card V + 1) ^ 2 +
              (((s.leaves.card - 1) + (t.leaves.card - 1)) * M ^ 2 + 1 * M ^ 2) := by
              rw [add_mul, one_mul]

/-- A global dirty set gives the explicit aggregate candidate bound. -/
theorem rankCandidateCount_global_le (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ) (D : Finset V) {k : ℕ} (hk : D.card ≤ k)
    (q : V → V → ℚ) (r : V) :
    let N := Fintype.card V
    let M := 4 * 16^k * (N + 1)^2
    rankCandidateCount q r (GlobalPorts.pass fun _ => D) T ≤
      N * (N + 1)^2 + (N - 1) * M^2 := by
  intro N M
  have hM (s : BinTree V) :
      (rankRunTable q r (GlobalPorts.pass fun _ => D) s).card ≤ M :=
    GlobalPorts.rankRunTable_global_card D hk q r s
  simpa only [hu, card_univ] using
    rankCandidateCount_le q r (GlobalPorts.pass fun _ => D) M hM T hT

/-- The input rows in one port group, before binary elimination. -/
def rankGroupInput (r : V) (pass : Test) (C : Finset V) (R : Finset Graph)
    (p : PortPair) : Finset Graph :=
  (rankCandidates r pass C R).filter fun G => ports C G = p

theorem rankGroupInput_card_le (r : V) (pass : Test) (C : Finset V)
    (R : Finset Graph) (p : PortPair) : (rankGroupInput r pass C R p).card ≤ R.card := by
  apply card_le_card
  intro G hG
  exact (mem_filter.mp (mem_filter.mp hG).1).1

/-- Binary elimination keeps no more rows than the input port group. -/
theorem rankGroup_card_le_input (q : V → V → ℚ) (r : V) (pass : Test)
    (C : Finset V) (R : Finset Graph) (p : PortPair) :
    (rankGroup q r C (rankCandidates r pass C R) p).card ≤
      (rankGroupInput r pass C R p).card := by
  let B := rankBoundary r p
  let S := rankCandidates r pass C R
  let group := S.filter fun G => ports C G = p
  let xs := group.sort (rankLE q)
  have hsub := BinaryBasis.selectBoundaryRepresentatives_sublist
    (boundaryVertices B) (⟨r, mem_insert_self r _⟩ : ↥B) (boundaryGraph B) xs
  unfold rankGroup rankGroupInput
  dsimp only
  calc
    (BinaryBasis.selectBoundaryRepresentatives (boundaryVertices B)
        (⟨r, mem_insert_self r _⟩ : ↥B) (boundaryGraph B) xs).toFinset.card
      ≤ (BinaryBasis.selectBoundaryRepresentatives (boundaryVertices B)
          (⟨r, mem_insert_self r _⟩ : ↥B) (boundaryGraph B) xs).length :=
        List.toFinset_card_le _
    _ ≤ xs.length := hsub.length_le
    _ = group.card := by simp [xs]

/-- The binary matrix has one coordinate for each rooted boundary coloring. -/
def boundaryCoordinateCount (r : V) (p : PortPair) : ℕ :=
  2 ^ ((rankBoundary r p).card - 1)

theorem rankGroup_card_le_coordinates (q : V → V → ℚ) (r : V) (C : Finset V)
    (S : Finset Graph) (p : PortPair) :
    (rankGroup q r C S p).card ≤ boundaryCoordinateCount r p := by
  let B := rankBoundary r p
  let group := S.filter fun G => ports C G = p
  let xs := group.sort (rankLE q)
  have hsel := BinaryBasis.selectBoundaryRepresentatives_length_le
    (boundaryVertices B) (⟨r, mem_insert_self r _⟩ : ↥B) (boundaryGraph B) xs
  unfold rankGroup boundaryCoordinateCount
  dsimp only
  calc
    (BinaryBasis.selectBoundaryRepresentatives (boundaryVertices B)
        (⟨r, mem_insert_self r _⟩ : ↥B) (boundaryGraph B) xs).toFinset.card
      ≤ (BinaryBasis.selectBoundaryRepresentatives (boundaryVertices B)
          (⟨r, mem_insert_self r _⟩ : ↥B) (boundaryGraph B) xs).length :=
        List.toFinset_card_le _
    _ ≤ 2 ^ (Fintype.card ↥B - 1) := hsel
    _ = 2 ^ (B.card - 1) := by rw [Fintype.card_coe]

/-- A global dirty set bounds the rank boundary. -/
theorem boundary_card_global_le (D : Finset V) {k : ℕ} (hk : D.card ≤ k)
    (r : V) {C : Finset V} {p : PortPair}
    (hp : p ∈ GlobalPorts.pools (fun _ => D) C) :
    (rankBoundary r p).card ≤ 2 * k + 3 := by
  rw [GlobalPorts.pools, mem_product, GlobalPorts.mem_portSets,
    GlobalPorts.mem_portSets] at hp
  have h₁ : p.1.card ≤ k + 1 := by
    have he := card_sdiff_add_card_inter p.1 D
    have hi := card_le_card (inter_subset_right : p.1 ∩ D ⊆ D)
    omega
  have h₂ : p.2.card ≤ k + 1 := by
    have he := card_sdiff_add_card_inter p.2 D
    have hi := card_le_card (inter_subset_right : p.2 ∩ D ⊆ D)
    omega
  unfold rankBoundary
  calc
    (insert r (symmDiff p.1 p.2)).card ≤ (symmDiff p.1 p.2).card + 1 :=
      card_insert_le _ _
    _ ≤ (p.1 ∪ p.2).card + 1 := by
      apply Nat.add_le_add_right (card_le_card ?_) 1
      intro x hx
      simp only [mem_symmDiff] at hx
      simp only [mem_union]
      tauto
    _ ≤ p.1.card + p.2.card + 1 := Nat.add_le_add_right (card_union_le p.1 p.2) 1
    _ ≤ 2 * k + 3 := by omega

theorem boundaryCoordinateCount_global_le (D : Finset V) {k : ℕ} (hk : D.card ≤ k)
    (r : V) {C : Finset V} {p : PortPair}
    (hp : p ∈ GlobalPorts.pools (fun _ => D) C) :
    boundaryCoordinateCount r p ≤ 2 ^ (2 * k + 2) := by
  unfold boundaryCoordinateCount
  apply Nat.pow_le_pow_right (by omega)
  have hcard := boundary_card_global_le D hk r hp
  omega

/-- For each port group, elimination keeps the smaller input or coordinate bound. -/
theorem global_rankGroup_card_le (D : Finset V) {k K : ℕ} (hk : D.card ≤ k)
    (q : V → V → ℚ) (r : V) (C : Finset V) (R : Finset Graph)
    (hR : R.card ≤ K) {p : PortPair} (hp : p ∈ GlobalPorts.pools (fun _ => D) C) :
    (rankGroup q r C (rankCandidates r (GlobalPorts.pass fun _ => D) C R) p).card ≤
      min K (2 ^ (2 * k + 2)) := by
  rw [le_min_iff]
  constructor
  · exact (rankGroup_card_le_input q r (GlobalPorts.pass fun _ => D) C R p).trans
      ((rankGroupInput_card_le r (GlobalPorts.pass fun _ => D) C R p).trans hR)
  · exact (rankGroup_card_le_coordinates q r C _ p).trans
      (boundaryCoordinateCount_global_le D hk r hp)

/-- Before elimination, a leaf port group has at most `(N+1)^2` rows. -/
theorem leaf_rankGroupInput_card_le (r : V) (pass : Test)
    (C : Finset V) (v : V) (p : PortPair) :
    (rankGroupInput r pass C (leafRaw v) p).card ≤ (Fintype.card V + 1)^2 :=
  (rankGroupInput_card_le r pass C (leafRaw v) p).trans (leafRaw_card v)

/-- Before elimination, an internal port group has at most the child-table product. -/
theorem node_rankGroupInput_card_le (r : V) (pass : Test) (C : Finset V)
    (L R : Finset Graph) (p : PortPair) :
    (rankGroupInput r pass C (joinRaw L R) p).card ≤ L.card * R.card :=
  (rankGroupInput_card_le r pass C (joinRaw L R) p).trans (joinRaw_card L R)

/-- The leaf bounds before and after elimination use the raw leaf count and the boundary rank. -/
theorem global_leaf_group_counts (D : Finset V) {k : ℕ} (hk : D.card ≤ k)
    (q : V → V → ℚ) (r v : V) (C : Finset V) {p : PortPair}
    (hp : p ∈ GlobalPorts.pools (fun _ => D) C) :
    (rankGroupInput r (GlobalPorts.pass fun _ => D) C (leafRaw v) p).card ≤
        (Fintype.card V + 1)^2 ∧
      (rankGroup q r C
        (rankCandidates r (GlobalPorts.pass fun _ => D) C (leafRaw v)) p).card ≤
        min ((Fintype.card V + 1)^2) (2 ^ (2 * k + 2)) := by
  constructor
  · exact leaf_rankGroupInput_card_le r (GlobalPorts.pass fun _ => D) C v p
  · exact global_rankGroup_card_le D hk q r C (leafRaw v) (leafRaw_card v) hp

/-- An internal group has `M^2` rows before elimination and the smaller rank bound after it. -/
theorem global_node_group_counts (D : Finset V) {k M : ℕ} (hk : D.card ≤ k)
    (q : V → V → ℚ) (r : V) (C : Finset V) (L R : Finset Graph)
    (hL : L.card ≤ M) (hR : R.card ≤ M) {p : PortPair}
    (hp : p ∈ GlobalPorts.pools (fun _ => D) C) :
    (rankGroupInput r (GlobalPorts.pass fun _ => D) C (joinRaw L R) p).card ≤ M^2 ∧
      (rankGroup q r C
        (rankCandidates r (GlobalPorts.pass fun _ => D) C (joinRaw L R)) p).card ≤
        min (M^2) (2 ^ (2 * k + 2)) := by
  have hraw : (joinRaw L R).card ≤ M^2 := by
    calc
      (joinRaw L R).card ≤ L.card * R.card := joinRaw_card L R
      _ ≤ M * M := Nat.mul_le_mul hL hR
      _ = M^2 := by rw [sq]
  constructor
  · exact (rankGroupInput_card_le r (GlobalPorts.pass fun _ => D) C (joinRaw L R) p).trans hraw
  · exact global_rankGroup_card_le D hk q r C (joinRaw L R) hraw hp

#print axioms rankCandidateCount_le
#print axioms rankCandidateCount_global_le
#print axioms rankGroup_card_le_input
#print axioms rankGroup_card_le_coordinates
#print axioms boundary_card_global_le
#print axioms boundaryCoordinateCount_global_le
#print axioms global_rankGroup_card_le
#print axioms leaf_rankGroupInput_card_le
#print axioms node_rankGroupInput_card_le
#print axioms global_leaf_group_counts
#print axioms global_node_group_counts

end TourDecomposition
