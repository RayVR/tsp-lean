import ArcReach
import BoundedDP

namespace TourDecomposition
open Finset TreeBalance TSPRealTours SelectedCutTours

variable {V : Type*} [LinearOrder V]
local notation "Graph" => Finset (V × V)
local notation "PortPair" => Finset V × Finset V
local notation "Test" => Finset V → PortPair → Bool

/-- The arc price uses rational arithmetic in the solver. -/
def rationalPrice (q : V → V → ℚ) (G : Graph) : ℚ := ∑ e ∈ G, q e.1 e.2

omit [LinearOrder V] in
theorem cast_price (q : V → V → ℚ) (G : Graph) :
    (rationalPrice q G : ℝ) = price (fun u v => (q u v : ℝ)) G := by
  simp only [rationalPrice,price,Rat.cast_sum]

/-- The cardinalities test source and target uniqueness. -/
def coverTest (G : Graph) : Bool :=
  decide ((sources G).card = G.card ∧ (targets G).card = G.card)

theorem coverTest_eq_true {G : Graph} : coverTest G = true ↔ partialCover G := by
  simp only [coverTest,decide_eq_true_eq,sources,targets,card_image_iff,partialCover]

variable [Fintype V]

/-- Apply the signature test only to accepted candidates. -/
def reduceTable (q : V → V → ℚ) (r : V) (pass : Test) (C : Finset V) (R : Finset Graph) :
    Finset Graph :=
  let S := R.filter fun G =>
    coverTest G && pass C (ports C G) && liveTest C (boundary r (ports C G)) G
  selectTagged S (fun G => (ports C G,signatureTest (boundary r (ports C G)) G))
    (rationalPrice q) arcTie

theorem reduceTable_eq (q : V → V → ℚ) (r : V) (pass : Test) (C : Finset V)
    (R : Finset Graph) (A : Finset PortPair) (hp : ∀ p, pass C p = true ↔ p ∈ A) :
    reduceTable q r pass C R =
      retain (fun u v => (q u v : ℝ)) r C A R := by
  classical
  have he : R.filter (fun G => coverTest G && pass C (ports C G) &&
        liveTest C (boundary r (ports C G)) G) = eligible r C A R := by
    ext G
    simp only [eligible,mem_filter,Bool.and_eq_true,coverTest_eq_true,hp,liveTest_eq_true,and_assoc]
  unfold reduceTable retain
  rw [he,selectTagged_eq]
  ext G
  simp only [mem_arcSelect,signatureTest_eq_signature,state,← cast_price,Rat.cast_le,Rat.cast_inj]

/-- Merge child tables and keep one entry for each boundary state. -/
def runTable (q : V → V → ℚ) (r : V) (pass : Test) : BinTree V → Finset Graph
  | .leaf v => reduceTable q r pass {v} (leafRaw v)
  | .node l t => reduceTable q r pass (l.leaves ∪ t.leaves)
      (joinRaw (runTable q r pass l) (runTable q r pass t))

theorem runTable_eq (q : V → V → ℚ) (r : V) (pass : Test) (A : Finset V → Finset PortPair)
    (hp : ∀ C p, pass C p = true ↔ p ∈ A C) (t : BinTree V) :
    runTable q r pass t = table (fun u v => (q u v : ℝ)) r A t := by
  induction t with
  | leaf v => rw [runTable,table]; exact reduceTable_eq _ _ _ _ _ _ (hp _)
  | node l t ihl iht =>
    rw [runTable,table,ihl,iht]
    exact reduceTable_eq _ _ _ _ _ _ (hp _)

/-- At the root, all cities must have one incoming and one outgoing arc.
A connected cover gives a tour. -/
def rootCovers (q : V → V → ℚ) (r : V) (pass : Test) (t : BinTree V) : Finset Graph :=
  (runTable q r pass t).filter fun G =>
    sources G = univ ∧ targets G = univ ∧ connectedTest G = true

theorem rootCovers_eq (q : V → V → ℚ) (r : V) (pass : Test) (A : Finset V → Finset PortPair)
    (hp : ∀ C p, pass C p = true ↔ p ∈ A C) (t : BinTree V) :
    rootCovers q r pass t = solutions (fun u v => (q u v : ℝ)) r A t := by
  classical
  ext G
  simp only [rootCovers,solutions,mem_filter,runTable_eq q r pass A hp,connectedTest_eq_true]

/-- Resolve cost ties by the colex order of the arc sets. -/
def bestArcs (q : V → V → ℚ) (r : V) (pass : Test) (t : BinTree V) : Graph :=
  (arcSelect (rootCovers q r pass t) (fun _ => ()) (rationalPrice q) arcTie).biUnion id

theorem bestArcs_spec (q : V → V → ℚ) (r : V) (pass : Test) (t : BinTree V)
    (h : (rootCovers q r pass t).Nonempty) :
    bestArcs q r pass t ∈ rootCovers q r pass t ∧
      ∀ J ∈ rootCovers q r pass t, rationalPrice q (bestArcs q r pass t) ≤ rationalPrice q J := by
  obtain ⟨G,hG⟩ := h
  let R := rootCovers q r pass t
  let k := fun _ : Graph => ()
  obtain ⟨J,hJ,_⟩ := arcSelect_complete R k (rationalPrice q) arcTie hG
  have hs : arcSelect R k (rationalPrice q) arcTie = {J} :=
    eq_singleton_iff_unique_mem.mpr ⟨hJ,fun i hi =>
      arcSelect_key_injective R k (rationalPrice q) arcTie arcTie_injective hi hJ rfl⟩
  have hb : bestArcs q r pass t = J := by
    change (arcSelect R k (rationalPrice q) arcTie).biUnion id = J
    rw [hs,singleton_biUnion]
    rfl
  rw [hb]
  exact ⟨(mem_arcSelect.mp hJ).1,fun i hi => ((mem_arcSelect.mp hJ).2 i hi rfl).1⟩

/-- A vertex in a cover has one successor. -/
def nextCity (G : Graph) (x : V) : V :=
  let S := univ.filter fun y => (x,y) ∈ G
  if h : S.Nonempty then S.min' h else x

/-- Read a specified number of steps from an arc set. -/
def follow (G : Graph) (x : V) : ℕ → List V
  | 0 => []
  | n+1 => let y := nextCity G x
           y :: follow G y n

private theorem nextCity_eq {G : Graph} (hG : partialCover G) {x y : V} (he : (x,y) ∈ G) :
    nextCity G x = y := by
  let S := univ.filter fun z => (x,z) ∈ G
  have h : S.Nonempty := ⟨y,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hs : (x,S.min' h) ∈ G := (mem_filter.mp (min'_mem S h)).2
  rw [nextCity]
  rw [dif_pos h]
  exact congrArg Prod.snd (hG.1 hs he rfl)

private theorem follow_path {G : Graph} (hG : partialCover G)
    {x z : V} (l : List V) (h : ∀ e ∈ arcs x l z, e ∈ G) :
    follow G x l.length = l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    rw [arcs_cons] at h
    have he : nextCity G x = y := nextCity_eq hG (h _ List.mem_cons_self)
    rw [List.length_cons,follow,he,ih (x := y) (fun e he' => h _ (List.mem_cons_of_mem _ he'))]

theorem follow_tour {r : V} {l : List V} (ht : IsTour r l) :
    follow (arcs r l r).toFinset r (Fintype.card V - 1) = l := by
  have hu : (r :: l).toFinset = univ := by
    ext x
    simpa using (List.mem_cons.mpr (ht.2.2 x) : x ∈ r :: l)
  have hn := List.nodup_cons.mpr ⟨ht.2.1,ht.1⟩
  have hl := List.toFinset_card_of_nodup hn
  rw [hu,card_univ,List.length_cons] at hl
  rw [hl,Nat.add_sub_cancel]
  exact follow_path (tour_cover ht).1 l (fun _ h => List.mem_toFinset.mpr h)

/-- The list contains each city other than the anchor in tour order. -/
def solve (q : V → V → ℚ) (r : V) (pass : Test) (t : BinTree V) : List V :=
  follow (bestArcs q r pass t) r (Fintype.card V - 1)

/-- The solver gives a global minimum if one optimal tour passes all local tests. -/
theorem solve_exact (q : V → V → ℚ) (r : V) (pass : Test) (A : Finset V → Finset PortPair)
    (hp : ∀ C p, pass C p = true ↔ p ∈ A C) (t : BinTree V)
    (hd : t.DisjointSubtrees) (hu : t.leaves = univ)
    (f : V × V → V) (hf : ∀ e, f e = e.1 ∨ f e = e.2)
    {l : List V} (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost (fun u v => (q u v : ℝ)) r l r ≤
        pathCost (fun u v => (q u v : ℝ)) r l' r)
    (hm : ∀ C ∈ t.subtrees, pass C (ports C (owned f C (arcs r l r).toFinset)) = true) :
    let c := fun u v => (q u v : ℝ)
    IsTour r (solve q r pass t) ∧ ∀ s, IsTour r s →
      pathCost c r (solve q r pass t) r ≤ pathCost c r s r := by
  obtain ⟨hne,hmin⟩ := solutions_exact _ r A t hd hu f hf ht ho
    fun C hC => (hp C _).mp (hm C hC)
  rw [← rootCovers_eq q r pass A hp] at hne hmin
  obtain ⟨hb,hcost⟩ := bestArcs_spec q r pass t hne
  obtain ⟨s,hs,he,hs'⟩ := hmin _ hb (fun J hJ => by
    rw [← cast_price,← cast_price,Rat.cast_le]
    exact hcost J hJ)
  rw [solve,← he,follow_tour hs]
  exact ⟨hs,hs'⟩

#print axioms solve
#print axioms solve_exact
#print axioms runTable_eq
#print axioms bestArcs_spec
end TourDecomposition
