import LocalSpectralMargin

/-!
# Path exclusions adjacent to a fixed tour edge

A fixed edge makes each internal path edge satisfy a non-strict exchange inequality.
The path successors also satisfy a Hall-type cardinality condition.
-/

namespace PathExclusion

/-- A tour has minimum cost in the set of tours with the same root. -/
def Optimal {V : Type*} (cost : V → V → ℝ) (root : V) (tour : List V) : Prop :=
  TSPRealTours.IsTour root tour ∧
    ∀ other, TSPRealTours.IsTour root other →
      TSPRealTours.pathCost cost root tour root ≤
        TSPRealTours.pathCost cost root other root

/-- Reversal preserves a tour. -/
theorem isTour_reverse {V : Type*} {root : V} {tour : List V}
    (h : TSPRealTours.IsTour root tour) :
    TSPRealTours.IsTour root tour.reverse := by
  refine ⟨tour.reverse_perm.symm.nodup h.1, ?_, ?_⟩
  · simpa using h.2.1
  · intro v
    simpa using h.2.2 v

/-- Reversal preserves optimality for symmetric costs. -/
theorem optimal_reverse {V : Type*} {cost : V → V → ℝ} {root : V} {tour : List V}
    (hsym : ∀ i j, cost i j = cost j i) (h : Optimal cost root tour) :
    Optimal cost root tour.reverse := by
  refine ⟨isTour_reverse h.1, ?_⟩
  intro other hother
  have hle := h.2 other.reverse (isTour_reverse hother)
  calc
    TSPRealTours.pathCost cost root tour.reverse root =
        TSPRealTours.pathCost cost root tour root :=
      (TSPRealTours.pathCost_reverse cost hsym root tour root).symm
    _ ≤ TSPRealTours.pathCost cost root other.reverse root := hle
    _ = TSPRealTours.pathCost cost root other root :=
      (TSPRealTours.pathCost_reverse cost hsym root other root).symm

/-- One internal path edge satisfies the exchange inequality adjacent to a fixed head edge. -/
theorem edge_le_of_optimal_head {V : Type*} {cost : V → V → ℝ}
    (hsym : ∀ i j, cost i j = cost j i) {a b x y : V} {pre post : List V}
    (h : Optimal cost a (b :: (pre ++ x :: y :: post))) :
    cost a b + cost x y ≤ cost a x + cost b y := by
  by_contra hle
  have hlt : cost a x + cost b y < cost a b + cost x y := lt_of_not_ge hle
  obtain ⟨htour, himprove⟩ := RobustTwoOptWitness.listExchange cost hsym a b x y pre post h.1 hlt
  exact (not_lt_of_ge (h.2 _ htour)) himprove

/-- All internal path edges satisfy the exchange inequality adjacent to a fixed head edge. -/
theorem chain_of_optimal_head {V : Type*} {cost : V → V → ℝ}
    (hsym : ∀ i j, cost i j = cost j i) {a b : V} {path : List V}
    (h : Optimal cost a (b :: path)) :
    path.Chain' fun x y => cost a b + cost x y ≤ cost a x + cost b y := by
  have aux : ∀ pre rest, path = pre ++ rest →
      rest.Chain' fun x y => cost a b + cost x y ≤ cost a x + cost b y := by
    intro pre rest heq
    induction rest generalizing pre with
    | nil => simp
    | cons x rest ih =>
        cases rest with
        | nil => simp
        | cons y post =>
            constructor
            · have hh : Optimal cost a (b :: (pre ++ x :: y :: post)) := by
                simpa [heq] using h
              exact edge_le_of_optimal_head hsym hh
            · apply ih (pre ++ [x])
              calc
                path = pre ++ x :: y :: post := heq
                _ = (pre ++ [x]) ++ y :: post := by simp
  exact aux [] path (by simp)

/-- A last fixed edge gives the same path inequalities after reversal. -/
theorem chain_of_optimal_last {V : Type*} {cost : V → V → ℝ}
    (hsym : ∀ i j, cost i j = cost j i) {a b : V} {path : List V}
    (h : Optimal cost a (path.reverse ++ [b])) :
    path.Chain' fun x y => cost a b + cost x y ≤ cost a x + cost b y := by
  have hr := optimal_reverse hsym h
  have heq : (path.reverse ++ [b]).reverse = b :: path := by simp
  rw [heq] at hr
  exact chain_of_optimal_head hsym hr

/-- Collect the path successors of the selected source vertices. -/
def successors {V : Type*} [DecidableEq V] (selected : Finset V) : List V → Finset V
  | x :: y :: rest =>
      if x ∈ selected then insert y (successors selected (y :: rest))
      else successors selected (y :: rest)
  | _ => ∅

/-- All collected successors occur after the first path vertex. -/
theorem successors_subset_tail {V : Type*} [DecidableEq V] (selected : Finset V)
    (x : V) (path : List V) :
    successors selected (x :: path) ⊆ path.toFinset := by
  induction path generalizing x with
  | nil => simp [successors]
  | cons y rest ih =>
      by_cases hx : x ∈ selected
      · simp only [successors, hx, if_true]
        intro z hz
        obtain rfl | hz := Finset.mem_insert.mp hz
        · simp
        · have := ih y hz
          simp_all
      · simp only [successors, hx, if_false]
        intro z hz
        have := ih y hz
        simp_all

/-- The removal of a vertex that is not on the path does not change its successors. -/
theorem successors_erase_of_not_mem {V : Type*} [DecidableEq V]
    (selected : Finset V) (x : V) (path : List V) (hx : x ∉ path) :
    successors (selected.erase x) path = successors selected path := by
  induction path with
  | nil => simp [successors]
  | cons y rest ih =>
      have hxy : y ≠ x := by
        intro hyx
        exact hx (by simp [hyx])
      have hxrest : x ∉ rest := by
        intro hxr
        exact hx (by simp [hxr])
      cases rest with
      | nil => simp [successors]
      | cons z tail =>
          simp [successors, hxy, ih hxrest]

/-- A path gives successors to all selected vertices, with a possible loss of one. -/
theorem card_le_successors_add_one {V : Type*} [DecidableEq V]
    (selected : Finset V) (path : List V) (hnodup : path.Nodup)
    (hsub : selected ⊆ path.toFinset) :
    selected.card ≤ (successors selected path).card + 1 := by
  induction path generalizing selected with
  | nil =>
      have : selected = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      simp [this, successors]
  | cons x path ih =>
      cases path with
      | nil =>
          have hc := Finset.card_le_card hsub
          simpa [successors] using hc
      | cons y rest =>
          have htailNodup : (y :: rest).Nodup := hnodup.tail
          by_cases hx : x ∈ selected
          · have hxTail : x ∉ y :: rest := hnodup.not_mem
            have hsubErase : selected.erase x ⊆ (y :: rest).toFinset := by
              intro z hz
              have hzSelected := (Finset.mem_erase.mp hz).2
              have hzPath := hsub hzSelected
              simp only [List.toFinset_cons, Finset.mem_insert] at hzPath
              simpa only [List.toFinset_cons, Finset.mem_insert] using
                hzPath.resolve_left (Finset.mem_erase.mp hz).1
            have hi := ih (selected.erase x) htailNodup hsubErase
            have herase := successors_erase_of_not_mem selected x (y :: rest) hxTail
            have hyNot : y ∉ successors selected (y :: rest) := by
              intro hy
              have hyTail := successors_subset_tail selected y rest hy
              exact htailNodup.not_mem (by simpa using hyTail)
            rw [herase] at hi
            rw [Finset.card_erase_of_mem hx] at hi
            simp only [successors, hx, if_true, Finset.card_insert_of_not_mem hyNot]
            omega
          · have hsubTail : selected ⊆ (y :: rest).toFinset := by
              intro z hz
              have hzPath := hsub hz
              simp only [List.toFinset_cons, Finset.mem_insert] at hzPath
              simpa only [List.toFinset_cons, Finset.mem_insert] using
                hzPath.resolve_left (by intro hzx; subst z; exact hx hz)
            have hi := ih selected htailNodup hsubTail
            simpa [successors, hx] using hi

/-- Collect all permitted successors of a selected set in a finite universe. -/
def possibleSuccessors {V : Type*} [DecidableEq V] (vertices selected : Finset V)
    (permitted : V → V → Prop) [DecidableRel permitted] : Finset V :=
  vertices.filter fun y => ∃ x ∈ selected, permitted x y

/-- Actual successors are included in each permitted successor set. -/
theorem successors_subset_possible {V : Type*} [DecidableEq V]
    (selected : Finset V) (permitted : V → V → Prop) [DecidableRel permitted]
    (path : List V) (hchain : path.Chain' permitted) :
    successors selected path ⊆ possibleSuccessors path.toFinset selected permitted := by
  induction path with
  | nil => simp [successors]
  | cons x path ih =>
      cases path with
      | nil => simp [successors]
      | cons y rest =>
          simp only [List.chain'_cons] at hchain
          have hxy := hchain.1
          have htail := hchain.2
          have hi := ih htail
          by_cases hx : x ∈ selected
          · simp only [successors, hx, if_true]
            intro z hz
            obtain rfl | hz := Finset.mem_insert.mp hz
            · simp only [possibleSuccessors, Finset.mem_filter]
              exact ⟨by simp, ⟨x, hx, hxy⟩⟩
            · have hz' := hi hz
              simp only [possibleSuccessors, Finset.mem_filter] at hz' ⊢
              have hzmem : z ∈ (x :: y :: rest).toFinset := by
                simp only [List.toFinset_cons, Finset.mem_insert]
                have hztail : z = y ∨ z ∈ rest.toFinset := by
                  simpa only [List.toFinset_cons, Finset.mem_insert] using hz'.1
                exact Or.inr hztail
              exact ⟨hzmem, hz'.2⟩
          · simp only [successors, hx, if_false]
            intro z hz
            have hz' := hi hz
            simp only [possibleSuccessors, Finset.mem_filter] at hz' ⊢
            have hzmem : z ∈ (x :: y :: rest).toFinset := by
              simp only [List.toFinset_cons, Finset.mem_insert]
              have hztail : z = y ∨ z ∈ rest.toFinset := by
                simpa only [List.toFinset_cons, Finset.mem_insert] using hz'.1
              exact Or.inr hztail
            exact ⟨hzmem, hz'.2⟩

/-- The permitted successor cardinality is not less than the selected cardinality minus one. -/
theorem hall_of_path {V : Type*} [DecidableEq V]
    (selected : Finset V) (permitted : V → V → Prop) [DecidableRel permitted]
    (path : List V) (hnodup : path.Nodup) (hchain : path.Chain' permitted)
    (hsub : selected ⊆ path.toFinset) :
    selected.card - 1 ≤ (possibleSuccessors path.toFinset selected permitted).card := by
  have hcard := card_le_successors_add_one selected path hnodup hsub
  have hsubset := successors_subset_possible selected permitted path hchain
  have hpossible := Finset.card_le_card hsubset
  omega

/-- The fixed-edge inequalities give the Hall-type cardinality condition. -/
theorem hall_of_optimal_head {V : Type*} [DecidableEq V]
    {cost : V → V → ℝ} (hsym : ∀ i j, cost i j = cost j i)
    {a b : V} {path : List V} (h : Optimal cost a (b :: path))
    (selected : Finset V) (hsub : selected ⊆ path.toFinset) :
    selected.card - 1 ≤
      (possibleSuccessors path.toFinset selected
        (fun x y => cost a b + cost x y ≤ cost a x + cost b y)).card := by
  exact hall_of_path selected _ path h.1.1.tail (chain_of_optimal_head hsym h) hsub

/-- A small target set cannot contain all successors of a larger selected set. -/
theorem certificate_contradiction {V : Type*} [DecidableEq V]
    (vertices selected target : Finset V)
    (permitted : V → V → Prop) [DecidableRel permitted]
    (path : List V) (hpath : path.toFinset = vertices)
    (hnodup : path.Nodup) (hchain : path.Chain' permitted)
    (hselected : selected ⊆ vertices) (hcard : target.card + 1 < selected.card)
    (hblocked : ∀ x ∈ selected, ∀ y ∈ vertices, y ∉ target → ¬permitted x y) : False := by
  have hhall := hall_of_path selected permitted path hnodup hchain (by simpa [hpath] using hselected)
  have hpossible : possibleSuccessors vertices selected permitted ⊆ target := by
    intro y hy
    simp only [possibleSuccessors, Finset.mem_filter] at hy
    by_contra hyt
    obtain ⟨x, hx, hxy⟩ := hy.2
    exact hblocked x hx y hy.1 hyt hxy
  have htarget := Finset.card_le_card hpossible
  rw [hpath] at hhall
  omega

/-- A path universe omits its root and fixed neighbor. It contains all other vertices. -/
theorem path_toFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {a b : V} {path : List V} (h : TSPRealTours.IsTour a (b :: path)) :
    path.toFinset = (Finset.univ.erase a).erase b := by
  ext x
  constructor
  · intro hx
    have hxa : x ≠ a := by
      intro hxa
      subst x
      apply h.2.1
      exact List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp hx))
    have hxb : x ≠ b := by
      intro hxb
      subst x
      exact h.1.not_mem (List.mem_toFinset.mp hx)
    simp [hxa, hxb]
  · intro hx
    have hx' : x ≠ b ∧ x ≠ a := by simpa using hx
    obtain hxa | hxin := h.2.2 x
    · exact False.elim (hx'.2 hxa)
    · simp only [List.mem_cons] at hxin
      exact List.mem_toFinset.mpr (hxin.resolve_left hx'.1)

/-- An edge is viable if it satisfies the exchange test and all prior exclusions. -/
def Viable {V : Type*} (cost : V → V → ℝ) (ruledOut : V → V → Prop)
    (a b x y : V) : Prop :=
  x ≠ y ∧ cost a b + cost x y ≤ cost a x + cost b y ∧ ¬ruledOut x y

/-- The benchmark certificate proves that no optimal tour has the specified fixed edge. -/
theorem excludes_of_certificate {V : Type*} [Fintype V] [DecidableEq V]
    {cost : V → V → ℝ} (hsym : ∀ i j, cost i j = cost j i)
    (ruledOut : V → V → Prop) [DecidableRel ruledOut]
    {a b : V} {path : List V} (h : Optimal cost a (b :: path))
    (hknown : path.Chain' fun x y => ¬ruledOut x y)
    (selected target : Finset V)
    (hselected : selected ⊆ (Finset.univ.erase a).erase b)
    (_htarget : target ⊆ (Finset.univ.erase a).erase b)
    (hcard : target.card + 1 < selected.card)
    (hblocked : ∀ x ∈ selected, ∀ y ∈ (Finset.univ.erase a).erase b,
      x ≠ y → y ∉ target →
        cost a x + cost b y < cost a b + cost x y ∨ ruledOut x y) : False := by
  let permitted := Viable cost ruledOut a b
  letI : DecidableRel permitted := by
    intro x y
    dsimp [permitted, Viable]
    infer_instance
  have hnumeric := chain_of_optimal_head hsym h
  have combine : ∀ (xs : List V), xs.Nodup →
      xs.Chain' (fun x y => cost a b + cost x y ≤ cost a x + cost b y) →
      xs.Chain' (fun x y => ¬ruledOut x y) → xs.Chain' permitted := by
    intro xs hnodup hnum hprior
    induction xs with
    | nil => simp
    | cons x xs ih =>
        cases xs with
        | nil => simp
        | cons y rest =>
            simp only [List.chain'_cons] at hnum hprior ⊢
            have hxy : x ≠ y := by
              intro hxy
              subst y
              exact hnodup.not_mem (by simp)
            refine ⟨⟨hxy, hnum.1, hprior.1⟩, ?_⟩
            exact ih hnodup.tail hnum.2 hprior.2
  have hchain : path.Chain' permitted :=
    combine path h.1.1.tail hnumeric hknown
  apply certificate_contradiction ((Finset.univ.erase a).erase b)
    selected target permitted path (path_toFinset_eq h.1) h.1.1.tail hchain hselected hcard
  intro x hx y hy hyt hxy
  rcases hxy with ⟨hxy, hle, hnotRuled⟩
  obtain himprove | hruled := hblocked x hx y hy hxy hyt
  · exact (not_lt_of_ge hle) himprove
  · exact hnotRuled hruled

#print axioms edge_le_of_optimal_head
#print axioms chain_of_optimal_head
#print axioms chain_of_optimal_last
#print axioms hall_of_path
#print axioms hall_of_optimal_head
#print axioms certificate_contradiction
#print axioms excludes_of_certificate

end PathExclusion

