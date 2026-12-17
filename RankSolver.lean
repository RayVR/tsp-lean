import RankRetain
import CertifiedSolver
import SolverBounds

namespace TourDecomposition
open Finset TreeBalance TSPRealTours SelectedCutTours

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "Graph" => Finset (V × V)
local notation "PortPair" => Finset V × Finset V
local notation "Test" => Finset V → PortPair → Bool

omit [Fintype V] in
theorem rationalPrice_union (q : V → V → ℚ) {G H : Graph} (hs : separate G H) :
    rationalPrice q (G ∪ H) = rationalPrice q G + rationalPrice q H :=
  sum_union hs.disjoint

/-- Merge child tables and apply the binary rank reduction. -/
def rankRunTable (q : V → V → ℚ) (r : V) (pass : Test) : BinTree V → Finset Graph
  | .leaf v => rankRetain q r pass {v} (leafRaw v)
  | .node l t => rankRetain q r pass (l.leaves ∪ t.leaves)
      (joinRaw (rankRunTable q r pass l) (rankRunTable q r pass t))

theorem rankRunTable_valid (q : V → V → ℚ) (r : V) (pass : Test)
    (A : Finset V → Finset PortPair) (hp : ∀ C p, pass C p = true ↔ p ∈ A C)
    {t : BinTree V} (hG : G ∈ rankRunTable q r pass t) : partialCover G := by
  cases t <;> rw [rankRunTable] at hG <;> exact (rankRetain_spec (hp _) hG).2.1

theorem rankRunTable_card (q : V → V → ℚ) (r : V) (pass : Test)
    (A : Finset V → Finset PortPair) (hp : ∀ C p, pass C p = true ↔ p ∈ A C)
    (t : BinTree V) (w : ℕ) (hw : ∀ p ∈ A t.leaves, p.1.card ≤ w ∧ p.2.card ≤ w) :
    (rankRunTable q r pass t).card ≤ (A t.leaves).card * 2^(2*w) := by
  cases t <;> rw [rankRunTable] <;> exact rankRetain_card q r pass _ _ _ (hp _) w hw

/-- Each feasible restriction has a rank-table representative that keeps its completion. -/
theorem rankRunTable_complete (q : V → V → ℚ) (r : V) (pass : Test)
    (A : Finset V → Finset PortPair) (hpA : ∀ C p, pass C p = true ↔ p ∈ A C)
    (hT : partialCover T) (f : V × V → V) (hf : ∀ e, f e = e.1 ∨ f e = e.2)
    (t : BinTree V) (hd : t.DisjointSubtrees)
    (hp : ∀ C ∈ t.subtrees, ports C (owned f C T) ∈ A C)
    (H : Graph) (hs : separate (owned f t.leaves T) H)
    (hc : connected (owned f t.leaves T ∪ H)) :
    ∃ J ∈ rankRunTable q r pass t,
      sources J = sources (owned f t.leaves T) ∧
      targets J = targets (owned f t.leaves T) ∧
      rationalPrice q J ≤ rationalPrice q (owned f t.leaves T) ∧ connected (J ∪ H) := by
  induction t generalizing H with
  | leaf v =>
      have hv : partialCover (owned f {v} T) := hT.mono (filter_subset _ _)
      have hm : owned f {v} T ∈ leafRaw v := mem_leafRaw v hv fun e he => by
        simpa only [mem_singleton] using owned_touches f hf {v} T he
      rw [rankRunTable,BinTree.leaves]
      exact rankRetain_complete q r pass _ _ _ (hpA _) hm hv
        (hp _ (mem_singleton_self _)) hs hc
  | node l t ihl iht =>
      obtain ⟨hdis,hl,ht⟩ := hd
      rw [BinTree.subtrees] at hp
      rw [BinTree.leaves,owned_union] at hs hc ⊢
      let L := owned f l.leaves T
      let R := owned f t.leaves T
      have hLR : separate L R := separate_owned hT f hdis
      obtain ⟨hhL,hhR⟩ := separate_union.mp hs.symm
      obtain ⟨X,hX,hsX,htX,hx,hcx⟩ := ihl hl
        (fun C h => hp C (mem_insert_of_mem (mem_union_left _ h))) (R ∪ H)
        (separate_union.mpr ⟨hLR,hhL.symm⟩) (by rw [← union_assoc]; exact hc)
      have hxR : separate X R := hLR.replace hsX htX
      have hxH : separate X H := hhL.symm.replace hsX htX
      obtain ⟨Y,hY,hsY,htY,hy,hcy⟩ := iht ht
        (fun C h => hp C (mem_insert_of_mem (mem_union_right _ h))) (X ∪ H)
        (separate_union.mpr ⟨hxR.symm,hhR.symm⟩) (by rw [union_left_comm]; exact hcx)
      have hxy : separate X Y := (hxR.symm.replace hsY htY).symm
      have hyH : separate Y H := hhR.symm.replace hsY htY
      have hsc : separate (X ∪ Y) H := (separate_union.mpr ⟨hxH.symm,hyH.symm⟩).symm
      have hcc : connected (X ∪ Y ∪ H) := by rw [union_assoc,union_left_comm]; exact hcy
      have hsu : sources (X ∪ Y) = sources (L ∪ R) := by
        rw [sources_union,sources_union,hsX,hsY]
      have htu : targets (X ∪ Y) = targets (L ∪ R) := by
        rw [targets_union,targets_union,htX,htY]
      have hpu : ports (l.leaves ∪ t.leaves) (X ∪ Y) ∈ A (l.leaves ∪ t.leaves) := by
        have h := hp _ (mem_insert_self _ _)
        rw [owned_union] at h
        unfold ports
        rw [hsu,htu]
        exact h
      have hpr : rationalPrice q (X ∪ Y) ≤ rationalPrice q (L ∪ R) := by
        rw [rationalPrice_union q hxy,rationalPrice_union q hLR]
        exact add_le_add hx hy
      obtain ⟨Z,hZ,hz₁,hz₂,hz,hcz⟩ := rankRetain_complete q r pass _ _ _ (hpA _)
        (mem_joinRaw hX hY hxy)
        ((rankRunTable_valid q r pass A hpA hX).join
          (rankRunTable_valid q r pass A hpA hY) hxy) hpu hsc hcc
      rw [rankRunTable]
      exact ⟨Z,hZ,hz₁.trans hsu,hz₂.trans htu,hz.trans hpr,hcz⟩

/-- Keep connected full covers at the root. -/
def rankRootCovers (q : V → V → ℚ) (r : V) (pass : Test) (t : BinTree V) : Finset Graph :=
  (rankRunTable q r pass t).filter fun G =>
    sources G = univ ∧ targets G = univ ∧ connectedTest G = true

/-- Select a minimum root cover. -/
def rankBestArcs (q : V → V → ℚ) (r : V) (pass : Test) (t : BinTree V) : Graph :=
  (arcSelect (rankRootCovers q r pass t) (fun _ => ()) (rationalPrice q) arcTie).biUnion id

theorem rankBestArcs_spec (q : V → V → ℚ) (r : V) (pass : Test) (t : BinTree V)
    (h : (rankRootCovers q r pass t).Nonempty) :
    rankBestArcs q r pass t ∈ rankRootCovers q r pass t ∧
      ∀ J ∈ rankRootCovers q r pass t,
        rationalPrice q (rankBestArcs q r pass t) ≤ rationalPrice q J := by
  obtain ⟨G,hG⟩ := h
  let R := rankRootCovers q r pass t
  let k := fun _ : Graph => ()
  obtain ⟨J,hJ,_⟩ := arcSelect_complete R k (rationalPrice q) arcTie hG
  have hs : arcSelect R k (rationalPrice q) arcTie = {J} :=
    eq_singleton_iff_unique_mem.mpr ⟨hJ,fun i hi =>
      arcSelect_key_injective R k (rationalPrice q) arcTie arcTie_injective hi hJ rfl⟩
  have hb : rankBestArcs q r pass t = J := by
    change (arcSelect R k (rationalPrice q) arcTie).biUnion id = J
    rw [hs,singleton_biUnion]
    rfl
  rw [hb]
  exact ⟨(mem_arcSelect.mp hJ).1,fun i hi => ((mem_arcSelect.mp hJ).2 i hi rfl).1⟩

/-- Read the minimum root cover as a tour. -/
def rankSolve (q : V → V → ℚ) (r : V) (pass : Test) (t : BinTree V) : List V :=
  follow (rankBestArcs q r pass t) r (Fintype.card V - 1)

/-- The solver is exact when one optimum passes each local test. -/
theorem rankSolve_exact (q : V → V → ℚ) (r : V) (pass : Test)
    (A : Finset V → Finset PortPair) (hpA : ∀ C p, pass C p = true ↔ p ∈ A C)
    (t : BinTree V) (hd : t.DisjointSubtrees) (hu : t.leaves = univ)
    (f : V × V → V) (hf : ∀ e, f e = e.1 ∨ f e = e.2)
    {l : List V} (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost (fun u v => (q u v : ℝ)) r l r ≤
      pathCost (fun u v => (q u v : ℝ)) r l' r)
    (hm : ∀ C ∈ t.subtrees, pass C (ports C (owned f C (arcs r l r).toFinset)) = true) :
    let c := fun u v => (q u v : ℝ)
    IsTour r (rankSolve q r pass t) ∧ ∀ s, IsTour r s →
      pathCost c r (rankSolve q r pass t) r ≤ pathCost c r s r := by
  intro c
  let T := (arcs r l r).toFinset
  obtain ⟨hcover,hsources,htargets,hconn⟩ := tour_cover ht
  have hcomplete := rankRunTable_complete q r pass A hpA hcover f hf t hd
    (fun C hC => (hpA C _).mp (hm C hC)) ∅
  rw [hu,owned_univ,union_empty] at hcomplete
  obtain ⟨J,hJ,hJs,hJt,hJcost,hJconn⟩ := hcomplete
    (by simp [separate,sources,targets]) hconn
  have hJroot : J ∈ rankRootCovers q r pass t := by
    exact mem_filter.mpr ⟨hJ,hJs.trans hsources,hJt.trans htargets,
      (connectedTest_eq_true.mpr (by simpa using hJconn))⟩
  obtain ⟨hbest,hmin⟩ := rankBestArcs_spec q r pass t ⟨J,hJroot⟩
  obtain ⟨hK,hKs,hKt,hKconn⟩ := mem_filter.mp hbest
  have hKvalid := rankRunTable_valid q r pass A hpA hK
  obtain ⟨s,hs,he⟩ := exists_isTour_of_arcFinset (rankBestArcs q r pass t)
    hKvalid.1 hKvalid.2 hKs hKt (connectedTest_eq_true.mp hKconn) r
  have hcost : pathCost c r s r ≤ pathCost c r l r := by
    have hrat := (hmin J hJroot).trans hJcost
    have hreal : (rationalPrice q (rankBestArcs q r pass t) : ℝ) ≤
        (rationalPrice q (arcs r l r).toFinset : ℝ) := by exact_mod_cast hrat
    have hprice : price c (rankBestArcs q r pass t) ≤ price c (arcs r l r).toFinset := by
      simpa only [c,cast_price] using hreal
    calc
      pathCost c r s r = price c (rankBestArcs q r pass t) := by
        rw [← sum_arcs_eq_pathCost c r s hs,he]
        rfl
      _ ≤ price c (arcs r l r).toFinset := hprice
      _ = pathCost c r l r := sum_arcs_eq_pathCost c r l ht
  have hfollow := follow_tour hs
  rw [he] at hfollow
  rw [rankSolve,hfollow]
  exact ⟨hs,fun s' hs' => hcost.trans (ho s' hs')⟩

/-- Existing portal pools give the improved binary rank table bound. -/
theorem rankPortTable_card (q : V → V → ℚ) (r : V) (pass : Test)
    (A : Finset V → Finset PortPair) (hpA : ∀ C p, pass C p = true ↔ p ∈ A C)
    (s : BinTree V) (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)
    (L k : ℕ) (z : Finset V → V)
    (he : ∀ C, A C ⊆ namePairs a H D L (2*k) 2 (z C))
    (hb : ∀ x, (namePairs a H D L (2*k) 2 x).card ≤
      (2*k+2+1) * ((2*Fintype.card V)^(8*2+1) *
        (24*(2*k+1))^(2*k+2) * (2*k+2).factorial)^2) :
    (rankRunTable q r pass s).card ≤
      ((2*k+2+1) * ((2*Fintype.card V)^(8*2+1) *
        (24*(2*k+1))^(2*k+2) * (2*k+2).factorial)^2) * 2^(2*(2*k+2)) := by
  refine (rankRunTable_card q r pass A hpA s (2*k+2) ?_).trans ?_
  · intro p hp
    exact namePairs_width _ _ _ _ _ _ _ (he _ hp)
  · exact Nat.mul_le_mul_right _ ((card_le_card (he _)).trans (hb _))

/-- The binary rank bound applies to each table of the solver with local exceptions. -/
theorem rankCertifiedTable_card (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ) (B : Finset V → Finset V) {k : ℕ}
    (hk : ∀ P ∈ T.sides, (B P).card ≤ k) (q : V → V → ℚ) (r : V) :
    let n := Fintype.card V
    let L := Nat.clog 2 n
    let t := T.buildRoot hT hu L (Nat.le_pow_clog (by decide) _)
    let pass := tests T.sides B t r L k
    ∀ s, (rankRunTable q r pass s).card ≤
      ((2*k+2+1) * ((2*n)^(8*2+1) *
        (24*(2*k+1))^(2*k+2) * (2*k+2).factorial)^2) * 2^(2*(2*k+2)) := by
  intro n L t pass s
  let H := 3*L
  let a := t.code H
  let D := cellList T.sides B a H
  let A := fun C => portFilter a H D L (2*k) 2 (representative r C)
  have hpA (C p) : pass C p = true ↔ p ∈ A C :=
    acceptPair_eq_true a D L k (representative r C) p
  have hn : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have hl : 2^L ≤ 2*n := clog_bound (Fintype.card_pos_iff.mpr ⟨r⟩)
  have hD : ∀ d j, (D d j).card ≤ 2*k := fun _ _ => boundaryList_size _ _ hk _
  apply rankPortTable_card q r pass A hpA s a H D L k (representative r)
  · exact fun C => portFilter_subset_namePairs _ _ _ _ _ _ _
  · intro x
    exact card_image_le.trans (key_count a H D 2 x hn hl le_rfl hD)

/-- Rebalance the supplied hierarchy and apply the binary rank solver. -/
def rankOptimize (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (B : Finset V → Finset V) (k : ℕ) (q : V → V → ℚ) (r : V) : List V :=
  let L := Nat.clog 2 (Fintype.card V)
  let t := T.buildRoot hT hu L (Nat.le_pow_clog (by decide) _)
  rankSolve q r (tests T.sides B t r L k) t

/-- The ranked solver is exact for the existing bounded-defect certificates. -/
theorem rankOptimize_exact (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ) (B : Finset V → Finset V) {k : ℕ}
    (hk : ∀ P ∈ T.sides, (B P).card ≤ k) (q : V → V → ℚ) (r : V)
    (hs : ∀ u v, q u v = q v u)
    (hg : ∀ P ∈ T.sides, ∀ u v x y, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
      u ∉ B P → v ∉ B P → x ∉ B P → y ∉ B P →
      u ≠ x → v ≠ y → q u x + q v y ≤ q u v + q x y) :
    let c := fun u v => (q u v : ℝ)
    let s := rankOptimize T hT hu B k q r
    IsTour r s ∧ ∀ l, IsTour r l → pathCost c r s r ≤ pathCost c r l r := by
  intro c
  let L := Nat.clog 2 (Fintype.card V)
  let H := 3*L
  have hn : Fintype.card V ≤ 2^L := Nat.le_pow_clog (by decide) _
  let t := T.buildRoot hT hu L hn
  let a := t.code H
  let D := cellList T.sides B a H
  have ht : BinTree.BuildSpec T.sides univ H t := BinTree.buildRoot_spec T hT hu L hn
  obtain ⟨hd,ht,hp,hh⟩ := ht
  have hf := fits_of_height hh
  have ha : ∀ x : V, a x < 2^H := fun x => BinTree.code_lt hf (by rw [ht]; simp)
  have hD : ∀ d j, (D d j).card ≤ 2*k := fun _ _ => boundaryList_size _ _ hk _
  have had (d : ℕ) (he : d ≤ H) (z : V) :
      IsTwoBoundary T.sides (univ.filter fun x => block a H d x = block a H d z) := by
    rw [← ht]
    exact hp _ (BinTree.prefixCell_mem_subtrees hd hf he (by rw [ht]; simp))
  obtain ⟨l,hl,ho,hclean⟩ :=
    coded_optimum (T.toBinarySplitSystem hT hu) B a H had c r
      (by intro u v; simp only [c,hs u v]) (by
        intro P hP u v x y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
        dsimp only [c]
        exact_mod_cast hg P hP u v x y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀)
  let A := fun C => portFilter a H D L (2*k) 2 (representative r C)
  refine rankSolve_exact q r (tests T.sides B t r L k) A
    (fun C p => acceptPair_eq_true a D L k (representative r C) p)
    t hd ht _ (name_endpoint a H D) hl ho ?_
  intro C hC
  let z := representative r C
  have hz : z ∈ C := representative_mem r (BinTree.nonempty_of_mem_subtrees hC)
  obtain ⟨d,he,hcell⟩ := BinTree.subtree_eq_prefixCell hd hf hC
  have hc : C = univ.filter fun x => block a H d x = block a H d z := by
    simpa only [BinTree.prefixCell,ht] using hcell z hz
  have heq := ports_at_prefix a H D z d hl
  dsimp only at heq
  rw [← hc] at heq
  rw [heq]
  apply (acceptPair_eq_true a D L k z _).mpr
  exact prefix_pair_mem_portFilter a H D L (2*k) 2 z r l hl d
    (entry_names a H D ha hD L z r l hl he (hclean z))

#print axioms rankRunTable_complete
#print axioms rankRunTable_card
#print axioms rankSolve_exact
#print axioms rankPortTable_card
#print axioms rankCertifiedTable_card
#print axioms rankOptimize_exact

end TourDecomposition
