import PathPropagation

/-!
# Reachability certificates for a Hamiltonian path

All vertex pairs on a directed Hamiltonian path are comparable by reachability.
Two closed, disjoint, and nonempty sets disprove this condition.
-/

namespace PathReach

/-- This relation uses only a finite vertex set. -/
def Within {V : Type*} (vertices : Finset V) (edge : V → V → Prop) (x y : V) : Prop :=
  x ∈ vertices ∧ y ∈ vertices ∧ edge x y

/-- Reachability uses only vertices in the specified finite set. -/
def Reachable {V : Type*} (vertices : Finset V) (edge : V → V → Prop) (x y : V) : Prop :=
  Relation.ReflTransGen (Within vertices edge) x y

/-- An edge chain reaches each subsequent vertex. -/
theorem reachable_of_chain_mem {V : Type*} {edge : V → V → Prop}
    {x y : V} {path : List V} (hchain : List.Chain edge x path) (hy : y ∈ path) :
    Relation.ReflTransGen edge x y := by
  induction hchain with
  | nil => simp at hy
  | cons hxy htail ih =>
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Relation.ReflTransGen.single hxy
      · exact Relation.ReflTransGen.head hxy (ih hy)

/-- Each pair of vertices in an edge chain is comparable by reachability. -/
theorem comparable_of_chain {V : Type*} {edge : V → V → Prop}
    {path : List V} (hchain : path.Chain' edge) {x y : V}
    (hx : x ∈ path) (hy : y ∈ path) :
    Relation.ReflTransGen edge x y ∨ Relation.ReflTransGen edge y x := by
  induction path with
  | nil => simp at hx
  | cons z path ih =>
      by_cases hxz : x = z
      · subst x
        by_cases hyz : y = z
        · subst y
          exact Or.inl Relation.ReflTransGen.refl
        · left
          apply reachable_of_chain_mem hchain
          simpa [hyz] using hy
      · by_cases hyz : y = z
        · subst y
          right
          apply reachable_of_chain_mem hchain
          simpa [hxz] using hx
        · have hxTail : x ∈ path := by simpa [hxz] using hx
          have hyTail : y ∈ path := by simpa [hyz] using hy
          cases path with
          | nil => simp at hxTail
          | cons w rest =>
              simp only [List.chain'_cons] at hchain
              exact ih hchain.2 hxTail hyTail

/-- A chain stays a chain after restriction to a set that contains all its vertices. -/
theorem chain_within {V : Type*} (vertices : Finset V) (edge : V → V → Prop)
    (path : List V) (hmem : ∀ z ∈ path, z ∈ vertices) (hchain : path.Chain' edge) :
    path.Chain' (Within vertices edge) := by
  induction path with
  | nil => simp
  | cons z path ih =>
      cases path with
      | nil => simp
      | cons w rest =>
          simp only [List.chain'_cons] at hchain ⊢
          constructor
          · exact ⟨hmem z (by simp), hmem w (by simp), hchain.1⟩
          · apply ih
            · intro u hu
              exact hmem u (by simp [hu])
            · exact hchain.2

/-- A path chain in its vertex set gives restricted reachability comparability. -/
theorem hamiltonian_comparable {V : Type*} [DecidableEq V]
    (vertices : Finset V) (edge : V → V → Prop) (path : List V)
    (hpath : path.toFinset = vertices) (hchain : path.Chain' edge)
    {x y : V} (hx : x ∈ vertices) (hy : y ∈ vertices) :
    Reachable vertices edge x y ∨ Reachable vertices edge y x := by
  have hmem : ∀ z ∈ path, z ∈ vertices := by
    intro z hz
    rw [← hpath]
    exact List.mem_toFinset.mpr hz
  have hwithin := chain_within vertices edge path hmem hchain
  apply comparable_of_chain hwithin
  · exact List.mem_toFinset.mp (by simpa [hpath] using hx)
  · exact List.mem_toFinset.mp (by simpa [hpath] using hy)

/-- A set is forward closed in a finite vertex set. -/
def ForwardClosed {V : Type*} (vertices : Finset V) (edge : V → V → Prop)
    (set : Finset V) : Prop :=
  set ⊆ vertices ∧ ∀ x ∈ set, ∀ y ∈ vertices, edge x y → y ∈ set

/-- A set contains all predecessors from the finite vertex set. -/
def ReverseClosed {V : Type*} (vertices : Finset V) (edge : V → V → Prop)
    (set : Finset V) : Prop :=
  set ⊆ vertices ∧ ∀ x ∈ set, ∀ y ∈ vertices, edge y x → y ∈ set

/-- Forward closure extends from edges to restricted reachability. -/
theorem mem_of_reachable_of_forwardClosed {V : Type*} {vertices set : Finset V}
    {edge : V → V → Prop} (hclosed : ForwardClosed vertices edge set)
    {x y : V} (hx : x ∈ set) (hreach : Reachable vertices edge x y) : y ∈ set := by
  induction hreach with
  | refl => exact hx
  | tail hreach hxy ih => exact hclosed.2 _ ih _ hxy.2.1 hxy.2.2

/-- This theorem gives the opposite restricted reachability proof. -/
theorem reachable_transpose {V : Type*} {vertices : Finset V} {edge : V → V → Prop}
    {x y : V} (hreach : Reachable vertices edge x y) :
    Reachable vertices (fun u v => edge v u) y x := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail hreach hxy ih =>
      exact Relation.ReflTransGen.head ⟨hxy.2.1, hxy.1, hxy.2.2⟩ ih

/-- Opposite closure extends from edges to restricted reachability. -/
theorem mem_of_reachable_of_reverseClosed {V : Type*} {vertices set : Finset V}
    {edge : V → V → Prop} (hclosed : ReverseClosed vertices edge set)
    {x y : V} (hy : y ∈ set) (hreach : Reachable vertices edge x y) : x ∈ set := by
  have hforward : ForwardClosed vertices (fun u v => edge v u) set :=
    ⟨hclosed.1, hclosed.2⟩
  exact mem_of_reachable_of_forwardClosed hforward hy (reachable_transpose hreach)

/-- Two incomparable forward-closed sets disprove a Hamiltonian path. -/
theorem no_path_of_forwardClosed {V : Type*} [DecidableEq V]
    (vertices left right : Finset V) (edge : V → V → Prop)
    (hleftRight : ¬left ⊆ right) (hrightLeft : ¬right ⊆ left)
    (hleftClosed : ForwardClosed vertices edge left)
    (hrightClosed : ForwardClosed vertices edge right)
    (path : List V) (hpath : path.toFinset = vertices) (hchain : path.Chain' edge) : False := by
  obtain ⟨x, hx, hxNotRight⟩ := Finset.not_subset.mp hleftRight
  obtain ⟨y, hy, hyNotLeft⟩ := Finset.not_subset.mp hrightLeft
  rcases hamiltonian_comparable vertices edge path hpath hchain
      (hleftClosed.1 hx) (hrightClosed.1 hy) with hxy | hyx
  · have hyInLeft := mem_of_reachable_of_forwardClosed hleftClosed hx hxy
    exact hyNotLeft hyInLeft
  · have hxInRight := mem_of_reachable_of_forwardClosed hrightClosed hy hyx
    exact hxNotRight hxInRight

/-- Two incomparable reverse-closed sets disprove a Hamiltonian path. -/
theorem no_path_of_reverseClosed {V : Type*} [DecidableEq V]
    (vertices left right : Finset V) (edge : V → V → Prop)
    (hleftRight : ¬left ⊆ right) (hrightLeft : ¬right ⊆ left)
    (hleftClosed : ReverseClosed vertices edge left)
    (hrightClosed : ReverseClosed vertices edge right)
    (path : List V) (hpath : path.toFinset = vertices) (hchain : path.Chain' edge) : False := by
  obtain ⟨x, hx, hxNotRight⟩ := Finset.not_subset.mp hleftRight
  obtain ⟨y, hy, hyNotLeft⟩ := Finset.not_subset.mp hrightLeft
  rcases hamiltonian_comparable vertices edge path hpath hchain
      (hleftClosed.1 hx) (hrightClosed.1 hy) with hxy | hyx
  · have hxInRight := mem_of_reachable_of_reverseClosed hrightClosed hy hxy
    exact hxNotRight hxInRight
  · have hyInLeft := mem_of_reachable_of_reverseClosed hleftClosed hx hyx
    exact hyNotLeft hyInLeft

/-- An optimal head-edge path uses only viable internal edges. -/
theorem viable_chain_of_optimal_head {V : Type*} {cost : V → V → ℝ}
    (hsym : ∀ i j, cost i j = cost j i) (ruledOut : V → V → Prop)
    {a b : V} {path : List V} (h : PathExclusion.Optimal cost a (b :: path))
    (hknown : path.Chain' fun x y => ¬ruledOut x y) :
    path.Chain' (PathExclusion.Viable cost ruledOut a b) := by
  have hnumeric := PathExclusion.chain_of_optimal_head hsym h
  have combine : ∀ (xs : List V), xs.Nodup →
      xs.Chain' (fun x y => cost a b + cost x y ≤ cost a x + cost b y) →
      xs.Chain' (fun x y => ¬ruledOut x y) →
      xs.Chain' (PathExclusion.Viable cost ruledOut a b) := by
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
            exact ⟨⟨hxy, hnum.1, hprior.1⟩,
              ih hnodup.tail hnum.2 hprior.2⟩
  exact combine path h.1.1.tail hnumeric hknown

/-- Swapped anchors transpose the viable relation for symmetric data. -/
theorem viable_swap_iff {V : Type*} {cost : V → V → ℝ}
    (hsym : ∀ i j, cost i j = cost j i) {ruledOut : V → V → Prop}
    (hrsym : ∀ i j, ruledOut i j ↔ ruledOut j i) (a b x y : V) :
    PathExclusion.Viable cost ruledOut b a x y ↔
      PathExclusion.Viable cost ruledOut a b y x := by
  simp only [PathExclusion.Viable]
  rw [hsym b a, hsym x y, hrsym x y]
  constructor
  · rintro ⟨hxy, hle, hr⟩
    exact ⟨Ne.symm hxy, by simpa [add_comm] using hle, hr⟩
  · rintro ⟨hyx, hle, hr⟩
    exact ⟨Ne.symm hyx, by simpa [add_comm] using hle, hr⟩

/-- Forward-closed viable sets give one directed head-edge certificate. -/
theorem head_excluded_of_forwardClosed {V : Type*} [Fintype V] [DecidableEq V]
    {cost : V → V → ℝ} (hsym : ∀ i j, cost i j = cost j i)
    (ruledOut : V → V → Prop) {a b : V} (left right : Finset V)
    (hleftRight : ¬left ⊆ right) (hrightLeft : ¬right ⊆ left)
    (hleftClosed : ForwardClosed ((Finset.univ.erase a).erase b)
      (PathExclusion.Viable cost ruledOut a b) left)
    (hrightClosed : ForwardClosed ((Finset.univ.erase a).erase b)
      (PathExclusion.Viable cost ruledOut a b) right) :
    ∀ path, PathExclusion.Optimal cost a (b :: path) →
      (path.Chain' fun x y => ¬ruledOut x y) → False := by
  intro path hoptimal hknown
  apply no_path_of_forwardClosed ((Finset.univ.erase a).erase b) left right
    (PathExclusion.Viable cost ruledOut a b) hleftRight hrightLeft
    hleftClosed hrightClosed path (PathExclusion.path_toFinset_eq hoptimal.1)
  exact viable_chain_of_optimal_head hsym ruledOut hoptimal hknown

/-- Reverse-closed viable sets give one directed head-edge certificate. -/
theorem head_excluded_of_reverseClosed {V : Type*} [Fintype V] [DecidableEq V]
    {cost : V → V → ℝ} (hsym : ∀ i j, cost i j = cost j i)
    (ruledOut : V → V → Prop) {a b : V} (left right : Finset V)
    (hleftRight : ¬left ⊆ right) (hrightLeft : ¬right ⊆ left)
    (hleftClosed : ReverseClosed ((Finset.univ.erase a).erase b)
      (PathExclusion.Viable cost ruledOut a b) left)
    (hrightClosed : ReverseClosed ((Finset.univ.erase a).erase b)
      (PathExclusion.Viable cost ruledOut a b) right) :
    ∀ path, PathExclusion.Optimal cost a (b :: path) →
      (path.Chain' fun x y => ¬ruledOut x y) → False := by
  intro path hoptimal hknown
  apply no_path_of_reverseClosed ((Finset.univ.erase a).erase b) left right
    (PathExclusion.Viable cost ruledOut a b) hleftRight hrightLeft
    hleftClosed hrightClosed path (PathExclusion.path_toFinset_eq hoptimal.1)
  exact viable_chain_of_optimal_head hsym ruledOut hoptimal hknown

/-- One forward-closed pair shows that no tour uses the endpoint pair in the two directions. -/
theorem propagate_closed_pair {V : Type*} [Fintype V] [DecidableEq V]
    {cost : V → V → ℝ} (hsym : ∀ i j, cost i j = cost j i)
    {ruledOut : V → V → Prop} (hrsym : ∀ i j, ruledOut i j ↔ ruledOut j i)
    (havoid : PathPropagation.AllOptimalAvoid cost ruledOut)
    {a b : V} (hab : a ≠ b) (left right : Finset V)
    (hleftRight : ¬left ⊆ right) (hrightLeft : ¬right ⊆ left)
    (hleftForward : ForwardClosed ((Finset.univ.erase a).erase b)
      (PathExclusion.Viable cost ruledOut a b) left)
    (hrightForward : ForwardClosed ((Finset.univ.erase a).erase b)
      (PathExclusion.Viable cost ruledOut a b) right) :
    ∀ r tour, PathExclusion.Optimal cost r tour →
      (a, b) ∉ SelectedCutTours.arcs r tour r ∧
      (b, a) ∉ SelectedCutTours.arcs r tour r := by
  apply PathPropagation.propagate_pair havoid hab
  · exact head_excluded_of_forwardClosed hsym ruledOut left right hleftRight hrightLeft
      hleftForward hrightForward
  · have leftSwap : ReverseClosed ((Finset.univ.erase b).erase a)
        (PathExclusion.Viable cost ruledOut b a) left := by
      constructor
      · intro x hx
        have hx' := hleftForward.1 hx
        simpa [Finset.mem_erase, and_comm] using hx'
      · intro x hx y hy hxy
        apply hleftForward.2 x hx y
        · simpa [Finset.mem_erase, and_comm] using hy
        · exact (viable_swap_iff hsym hrsym a b y x).mp hxy
    have rightSwap : ReverseClosed ((Finset.univ.erase b).erase a)
        (PathExclusion.Viable cost ruledOut b a) right := by
      constructor
      · intro x hx
        have hx' := hrightForward.1 hx
        simpa [Finset.mem_erase, and_comm] using hx'
      · intro x hx y hy hxy
        apply hrightForward.2 x hx y
        · simpa [Finset.mem_erase, and_comm] using hy
        · exact (viable_swap_iff hsym hrsym a b y x).mp hxy
    exact head_excluded_of_reverseClosed hsym ruledOut left right hleftRight hrightLeft
      leftSwap rightSwap

#print axioms hamiltonian_comparable
#print axioms no_path_of_forwardClosed
#print axioms no_path_of_reverseClosed
#print axioms viable_swap_iff
#print axioms propagate_closed_pair

end PathReach

