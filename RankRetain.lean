import BoundaryGlue
import BinaryBasis
import ExactSolver

namespace TourDecomposition
open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "Graph" => Finset (V × V)
local notation "PortPair" => Finset V × Finset V
local notation "Test" => Finset V → PortPair → Bool

/-- The rank boundary keeps only unmatched source and target ports. -/
def rankBoundary (r : V) (p : PortPair) : Finset V :=
  insert r (symmDiff p.1 p.2)

omit [Fintype V] in
theorem symmDiff_ports (C : Finset V) (G : Graph) :
    symmDiff (ports C G).1 (ports C G).2 = symmDiff (sources G) (targets G) := by
  ext x
  simp only [mem_symmDiff, ports, mem_union, mem_sdiff]
  tauto

/-- The executable eligibility tests used before the rank reduction. -/
def rankCandidates (r : V) (pass : Test) (C : Finset V) (R : Finset Graph) : Finset Graph :=
  R.filter fun G =>
    coverTest G && pass C (ports C G) &&
      liveTest (sources G) (rankBoundary r (ports C G)) G

/-- A total key sorts candidates by price and then by their arc set. -/
def rankKey (q : V → V → ℚ) (G : Graph) : ℚ ×ₗ Finset.Colex (V ×ₗ V) :=
  toLex (rationalPrice q G,arcTie G)

omit [Fintype V] in
theorem rankKey_injective (q : V → V → ℚ) : Function.Injective (rankKey q) := by
  intro G J h
  apply arcTie_injective
  exact congrArg (fun k => k.2) (toLex.injective h)

def rankLE (q : V → V → ℚ) (G J : Graph) : Prop :=
  rankKey q G ≤ rankKey q J

instance rankLEDecidable (q : V → V → ℚ) : DecidableRel (rankLE q) :=
  fun _ _ => by unfold rankLE; infer_instance

instance rankLETrans (q : V → V → ℚ) : IsTrans Graph (rankLE q) :=
  ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩

instance rankLEAntisymm (q : V → V → ℚ) : IsAntisymm Graph (rankLE q) :=
  ⟨fun _ _ h₁ h₂ => rankKey_injective q (le_antisymm h₁ h₂)⟩

instance rankLETotal (q : V → V → ℚ) : IsTotal Graph (rankLE q) :=
  ⟨fun _ _ => le_total _ _⟩

/-- The boundary vertices in their induced order. -/
def boundaryVertices (B : Finset V) : List ↥B :=
  (univ : Finset ↥B).sort (· ≤ ·)

/-- Select a binary representative family from one port group. -/
def rankGroup (q : V → V → ℚ) (r : V) (C : Finset V)
    (S : Finset Graph) (p : PortPair) : Finset Graph :=
  let B := rankBoundary r p
  let xs := (S.filter fun G => ports C G = p).sort
    (rankLE q)
  (BinaryBasis.selectBoundaryRepresentatives (boundaryVertices B)
    ⟨r,mem_insert_self r _⟩ (boundaryGraph B) xs).toFinset

/-- Apply the binary rank reduction to each actual port group. -/
def rankRetain (q : V → V → ℚ) (r : V) (pass : Test)
    (C : Finset V) (R : Finset Graph) : Finset Graph :=
  let S := rankCandidates r pass C R
  (S.image (ports C)).biUnion (rankGroup q r C S)

omit [Fintype V] in
private theorem rankKey_le_cost {q : V → V → ℚ} {G J : Graph}
    (h : rankKey q G ≤ rankKey q J) : rationalPrice q G ≤ rationalPrice q J := by
  simpa [rankKey] using Prod.Lex.monotone_fst (rankKey q G) (rankKey q J) h

theorem rankRetain_spec {q : V → V → ℚ} {r : V} {pass : Test}
    {C : Finset V} {R : Finset Graph} {A : Finset PortPair}
    (hp : ∀ p, pass C p = true ↔ p ∈ A) (hG : G ∈ rankRetain q r pass C R) :
    G ∈ R ∧ partialCover G ∧ ports C G ∈ A ∧
      live (sources G) (rankBoundary r (ports C G)) G := by
  classical
  unfold rankRetain at hG
  dsimp only at hG
  obtain ⟨p,hpS,hG⟩ := mem_biUnion.mp hG
  obtain ⟨K,hKS,rfl⟩ := mem_image.mp hpS
  unfold rankGroup at hG
  dsimp only at hG
  have hsub := BinaryBasis.selectBoundaryRepresentatives_sublist
    (boundaryVertices (rankBoundary r (ports C K)))
    (⟨r,mem_insert_self r _⟩ : ↥(rankBoundary r (ports C K)))
    (boundaryGraph (rankBoundary r (ports C K)))
    (Finset.sort (rankLE q)
      ((rankCandidates r pass C R).filter fun J => ports C J = ports C K))
  have hmem : G ∈ (rankCandidates r pass C R).filter
      (fun J => ports C J = ports C K) := by
    exact (Finset.mem_sort (rankLE q)).mp (hsub.subset (List.mem_toFinset.mp hG))
  obtain ⟨hcan,hports⟩ := mem_filter.mp hmem
  obtain ⟨hR,hcover,hpass,hlive⟩ : G ∈ R ∧ partialCover G ∧
      pass C (ports C G) = true ∧
        live (sources G) (rankBoundary r (ports C G)) G := by
    simpa only [rankCandidates,mem_filter,Bool.and_eq_true,coverTest_eq_true,
      liveTest_eq_true,and_assoc] using hcan
  exact ⟨hR,hcover,(hp _).mp hpass,hlive⟩

omit [Fintype V] in
private theorem sourceBorder (r : V) (C : Finset V) (G : Graph) :
    ∀ e ∈ G, (e.1 ∈ sources G ∨ e.1 ∈ rankBoundary r (ports C G)) ∧
      (e.2 ∈ sources G ∨ e.2 ∈ rankBoundary r (ports C G)) := by
  intro e he
  constructor
  · exact Or.inl (src_mem he)
  · by_cases hs : e.2 ∈ sources G
    · exact Or.inl hs
    · apply Or.inr
      rw [rankBoundary, symmDiff_ports]
      simp only [mem_insert, mem_symmDiff]
      exact Or.inr (Or.inr ⟨tgt_mem he, hs⟩)

omit [Fintype V] in
private theorem sourceExterior (r : V) (C : Finset V) {G H : Graph}
    (hs : separate G H) :
    ∀ e ∈ H, (e.1 ∉ sources G ∨ e.1 ∈ rankBoundary r (ports C G)) ∧
      (e.2 ∉ sources G ∨ e.2 ∈ rankBoundary r (ports C G)) := by
  intro e he
  have hsource : e.1 ∉ sources G :=
    disjoint_left.mp hs.1.symm (src_mem he)
  have htarget : e.2 ∉ targets G :=
    disjoint_left.mp hs.2.symm (tgt_mem he)
  constructor
  · exact Or.inl hsource
  · by_cases hnot : e.2 ∉ sources G
    · exact Or.inl hnot
    · apply Or.inr
      rw [rankBoundary, symmDiff_ports]
      simp only [mem_insert, mem_symmDiff]
      exact Or.inr (Or.inl ⟨not_not.mp hnot, htarget⟩)

/-- Each connected completion has a representative at the same or a lower price. -/
theorem rankRetain_complete (q : V → V → ℚ) (r : V) (pass : Test)
    (C : Finset V) (A : Finset PortPair) (R : Finset Graph)
    (hp : ∀ p, pass C p = true ↔ p ∈ A)
    (hg : G ∈ R) (hv : partialCover G) (hports : ports C G ∈ A)
    (hs : separate G H) (hc : connected (G ∪ H)) :
    ∃ J ∈ rankRetain q r pass C R, sources J = sources G ∧ targets J = targets G ∧
      rationalPrice q J ≤ rationalPrice q G ∧ connected (J ∪ H) := by
  classical
  let p := ports C G
  let B := rankBoundary r p
  let S := rankCandidates r pass C R
  let group := S.filter fun J => ports C J = p
  let xs := group.sort (rankLE q)
  have hB : B.Nonempty := insert_nonempty _ _
  have hborder := sourceBorder r C G
  have hext := sourceExterior r C hs
  have hliveG : live (sources G) B G := live_of_connected hc hB hborder hext
  have hGS : G ∈ S := by
    simp only [S,rankCandidates,mem_filter,Bool.and_eq_true,coverTest_eq_true,
      liveTest_eq_true,and_assoc]
    exact ⟨hg,hv,(hp p).mpr hports,hliveG⟩
  have hGgroup : G ∈ group := mem_filter.mpr ⟨hGS,rfl⟩
  have hGxs : G ∈ xs := (Finset.mem_sort (rankLE q)).mpr hGgroup
  have hsorted : xs.Pairwise fun J K => rationalPrice q J ≤ rationalPrice q K :=
    (Finset.sort_sorted (rankLE q) group).imp rankKey_le_cost
  have hboundary : BoundaryRank.connected (boundaryGraph B G ∪ boundaryGraph B H) :=
    boundaryGraph_connected_of_connected hc hB hborder hext
  obtain ⟨J,hJ,hcost,hconn⟩ := BinaryBasis.selectBoundaryRepresentatives_connected
    (boundaryVertices B) (fun b => (Finset.mem_sort (· ≤ ·)).mpr (mem_univ b))
    (⟨r,mem_insert_self r _⟩ : ↥B) (boundaryGraph B) (rationalPrice q) xs hsorted
    G hGxs (boundaryGraph B H) hboundary
  have hJgroup : J ∈ group := by
    apply (Finset.mem_sort (rankLE q)).mp
    exact (BinaryBasis.selectBoundaryRepresentatives_sublist
      (boundaryVertices B) (⟨r,mem_insert_self r _⟩ : ↥B)
      (boundaryGraph B) xs).subset hJ
  have hJS : J ∈ S := (mem_filter.mp hJgroup).1
  have hJports : ports C J = p := (mem_filter.mp hJgroup).2
  have hJretain : J ∈ rankRetain q r pass C R := by
    unfold rankRetain
    dsimp only
    apply mem_biUnion.mpr
    refine ⟨p,mem_image.mpr ⟨G,hGS,rfl⟩,?_⟩
    unfold rankGroup
    dsimp only
    exact List.mem_toFinset.mpr hJ
  have hJspec := rankRetain_spec hp hJretain
  have hJsources : sources J = sources G := by
    rw [sources_eq C J,sources_eq C G,hJports]
  have hJtargets : targets J = targets G := by
    rw [targets_eq C J,targets_eq C G,hJports]
  have hHborder : ∀ e ∈ H,
      (e.1 ∈ (sources G)ᶜ ∨ e.1 ∈ B) ∧
        (e.2 ∈ (sources G)ᶜ ∨ e.2 ∈ B) := by
    intro e he
    simpa only [mem_compl] using hext e he
  have hGext : ∀ e ∈ G,
      (e.1 ∉ (sources G)ᶜ ∨ e.1 ∈ B) ∧
        (e.2 ∉ (sources G)ᶜ ∨ e.2 ∈ B) := by
    intro e he
    simpa only [mem_compl,not_not] using hborder e he
  have hliveH : live (sources G)ᶜ B H :=
    live_of_connected (by simpa [union_comm] using hc) hB hHborder hGext
  have hJlive : live (sources G) B J := by
    have hlive := hJspec.2.2.2
    dsimp only [B,p] at hlive ⊢
    rw [hJports,hJsources] at hlive
    exact hlive
  exact ⟨J,hJretain,hJsources,hJtargets,hcost,
    connected_of_boundaryGraph_connected hconn hJlive hliveH hB⟩

/-- The binary rank reduction keeps at most `2^(2*w)` graphs for each port pair. -/
theorem rankRetain_card (q : V → V → ℚ) (r : V) (pass : Test)
    (C : Finset V) (A : Finset PortPair) (R : Finset Graph)
    (hp : ∀ p, pass C p = true ↔ p ∈ A) (w : ℕ)
    (hw : ∀ p ∈ A, p.1.card ≤ w ∧ p.2.card ≤ w) :
    (rankRetain q r pass C R).card ≤ A.card * 2^(2*w) := by
  classical
  let S := rankCandidates r pass C R
  let P := S.image (ports C)
  have hPA : P ⊆ A := by
    intro p hpP
    obtain ⟨G,hGS,rfl⟩ := mem_image.mp hpP
    have hpass : pass C (ports C G) = true := by
      have htest := (mem_filter.mp hGS).2
      simp only [Bool.and_eq_true,and_assoc] at htest
      exact htest.2.1
    exact (hp _).mp hpass
  have hgroup : ∀ p ∈ P, (rankGroup q r C S p).card ≤ 2^(2*w) := by
    intro p hpP
    have hpA := hPA hpP
    have hpw := hw p hpA
    let B := rankBoundary r p
    let group := S.filter fun G => ports C G = p
    let xs := group.sort (rankLE q)
    have hsel := BinaryBasis.selectBoundaryRepresentatives_length_le
      (boundaryVertices B) (⟨r,mem_insert_self r _⟩ : ↥B) (boundaryGraph B) xs
    have hsymm : (symmDiff p.1 p.2).card ≤ p.1.card + p.2.card := by
      refine (card_le_card ?_).trans (card_union_le p.1 p.2)
      intro x hx
      simp only [mem_symmDiff] at hx
      simp only [mem_union]
      tauto
    have hcardB : B.card ≤ 2*w+1 := by
      apply (card_insert_le _ _).trans
      omega
    change (BinaryBasis.selectBoundaryRepresentatives (boundaryVertices B)
      (⟨r,mem_insert_self r _⟩ : ↥B) (boundaryGraph B) xs).toFinset.card ≤ 2^(2*w)
    calc
      (BinaryBasis.selectBoundaryRepresentatives (boundaryVertices B)
          (⟨r,mem_insert_self r _⟩ : ↥B) (boundaryGraph B) xs).toFinset.card ≤
          (BinaryBasis.selectBoundaryRepresentatives (boundaryVertices B)
            (⟨r,mem_insert_self r _⟩ : ↥B) (boundaryGraph B) xs).length := by
            exact List.toFinset_card_le _
      _ ≤ 2^(Fintype.card ↥B - 1) := hsel
      _ ≤ 2^(2*w) := by
        apply Nat.pow_le_pow_right (by omega)
        rw [Fintype.card_coe]
        omega
  unfold rankRetain
  dsimp only
  change (P.biUnion (rankGroup q r C S)).card ≤ A.card * 2 ^ (2*w)
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul P (fun p => (rankGroup q r C S p).card) (2^(2*w)) hgroup).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card hPA)

#print axioms rankRetain_spec
#print axioms rankRetain_complete
#print axioms rankRetain_card

end TourDecomposition
