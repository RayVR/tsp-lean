import TourArcs
import Mathlib.Data.List.Rotate

namespace PairCycle
open TSPRealTours

section ColumnOrders

variable {I : Type*}

/-- A Q-node order is a nonempty list of distinct columns that covers `I`. -/
def IsColumnOrder (cols : List I) : Prop :=
  cols ≠ [] ∧ cols.Nodup ∧ ∀ i : I, i ∈ cols

/-- Expand one oriented column into its two ordered vertices. -/
def pairBlock (p : I × Bool) : List (I × Bool) :=
  [(p.1, p.2), (p.1, !p.2)]

/-- Expand a list of oriented columns into a sequence of vertices. -/
def orientedVerticesOfPairs (ps : List (I × Bool)) : List (I × Bool) :=
  ps.flatMap pairBlock

/-- Expand a list of columns with an orientation vector into a sequence of vertices. -/
def orientedVertices (cols : List I) (σ : I → Bool) : List (I × Bool) :=
  orientedVerticesOfPairs (cols.map fun i => (i, σ i))

@[simp] theorem orientedVerticesOfPairs_nil :
    orientedVerticesOfPairs ([] : List (I × Bool)) = [] := rfl

@[simp] theorem orientedVerticesOfPairs_cons (p : I × Bool) (ps : List (I × Bool)) :
    orientedVerticesOfPairs (p :: ps) =
      (p.1, p.2) :: (p.1, !p.2) :: orientedVerticesOfPairs ps := rfl

theorem orientedVerticesOfPairs_append (ps qs : List (I × Bool)) :
    orientedVerticesOfPairs (ps ++ qs) =
      orientedVerticesOfPairs ps ++ orientedVerticesOfPairs qs := by
  simp [orientedVerticesOfPairs, List.flatMap_append]

@[simp] theorem orientedVertices_nil (σ : I → Bool) :
    orientedVertices ([] : List I) σ = [] := rfl

@[simp] theorem orientedVertices_cons (i : I) (rest : List I) (σ : I → Bool) :
    orientedVertices (i :: rest) σ =
      (i, σ i) :: (i, !(σ i)) :: orientedVertices rest σ := rfl

theorem orientedVertices_append (cols₁ cols₂ : List I) (σ : I → Bool) :
    orientedVertices (cols₁ ++ cols₂) σ =
      orientedVertices cols₁ σ ++ orientedVertices cols₂ σ := by
  simp [orientedVertices, List.map_append, orientedVerticesOfPairs_append]

theorem orientedVerticesOfPairs_reverse (ps : List (I × Bool)) :
    (orientedVerticesOfPairs ps).reverse =
      orientedVerticesOfPairs (ps.reverse.map fun p => (p.1, !p.2)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i, b⟩
    simp [orientedVerticesOfPairs_append, ih]

theorem orientedVertices_reverse (cols : List I) (σ : I → Bool) :
    (orientedVertices cols σ).reverse =
      orientedVertices cols.reverse (fun i => !(σ i)) := by
  unfold orientedVertices
  rw [orientedVerticesOfPairs_reverse, List.map_reverse, List.map_map, ← List.map_reverse]
  rfl

theorem mem_orientedVerticesOfPairs (ps : List (I × Bool)) (i : I) (b : Bool) :
    (i, b) ∈ orientedVerticesOfPairs ps ↔ i ∈ ps.map Prod.fst := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨j, c⟩
    simp only [orientedVerticesOfPairs_cons, List.mem_cons, List.map_cons, ih, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | h)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · cases b <;> cases c <;> simp
      · exact Or.inr (Or.inr h)

theorem nodup_orientedVerticesOfPairs {ps : List (I × Bool)}
    (h : (ps.map Prod.fst).Nodup) :
    (orientedVerticesOfPairs ps).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨i, b⟩
    simp only [List.map_cons, List.nodup_cons] at h
    rcases h with ⟨hi, hps⟩
    simp only [orientedVerticesOfPairs_cons, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨?_, ?_⟩, ?_, ih hps⟩
    · intro heq
      have hb : b = !b := (Prod.mk.inj heq).2
      cases b <;> cases hb
    · intro hm
      exact hi ((mem_orientedVerticesOfPairs ps i b).mp hm)
    · intro hm
      exact hi ((mem_orientedVerticesOfPairs ps i (!b)).mp hm)

theorem isTour_of_pairs (i₀ : I) (b₀ : Bool) (ps : List (I × Bool))
    (hord : IsColumnOrder (i₀ :: ps.map Prod.fst)) :
    IsTour (i₀, b₀) ((i₀, !b₀) :: orientedVerticesOfPairs ps) := by
  have hnd : (orientedVerticesOfPairs ((i₀, b₀) :: ps)).Nodup :=
    nodup_orientedVerticesOfPairs hord.2.1
  rw [orientedVerticesOfPairs_cons, List.nodup_cons] at hnd
  refine ⟨hnd.2, hnd.1, fun v => ?_⟩
  rcases v with ⟨i, b⟩
  have hmem : (i, b) ∈ orientedVerticesOfPairs ((i₀, b₀) :: ps) :=
    (mem_orientedVerticesOfPairs ((i₀, b₀) :: ps) i b).mpr (hord.2.2 i)
  simpa only [orientedVerticesOfPairs_cons, List.mem_cons] using hmem

/-- Make an orientation vector from a list of column-orientation pairs. -/
def orientOfPairs [DecidableEq I] : List (I × Bool) → I → Bool
  | [], _ => false
  | (j, b) :: rest, i => if i = j then b else orientOfPairs rest i

theorem map_orientOfPairs [DecidableEq I] {ps : List (I × Bool)}
    (h : (ps.map Prod.fst).Nodup) :
    (ps.map Prod.fst).map (fun i => (i, orientOfPairs ps i)) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨j, b⟩
    simp only [List.map_cons, List.nodup_cons] at h
    rcases h with ⟨hj, hps⟩
    simp only [List.map_cons, orientOfPairs, ite_true]
    refine congrArg (List.cons (j, b)) ?_
    have hcongr :
        (ps.map Prod.fst).map (fun i => (i, if i = j then b else orientOfPairs ps i)) =
          (ps.map Prod.fst).map (fun i => (i, orientOfPairs ps i)) := by
      refine List.map_congr_left ?_
      intro i hi
      have hij : i ≠ j := fun heq => hj (heq ▸ hi)
      simp [hij]
    rw [hcongr, ih hps]

/-- Anchor vertex for the canonical oriented tour of `i₀ :: rest`. -/
def orientedAnchor (i₀ : I) (σ : I → Bool) : I × Bool :=
  (i₀, σ i₀)

/-- Tail vertex list for the canonical oriented tour of `i₀ :: rest`. -/
def orientedTail (i₀ : I) (rest : List I) (σ : I → Bool) : List (I × Bool) :=
  (i₀, !(σ i₀)) :: orientedVertices rest σ

/-- Closed tour cost for a column order and an orientation vector. -/
def orientedTourCost (c : (I × Bool) → (I × Bool) → ℝ)
    (i₀ : I) (rest : List I) (σ : I → Bool) : ℝ :=
  pathCost c (orientedAnchor i₀ σ) (orientedTail i₀ rest σ) (orientedAnchor i₀ σ)

theorem isTour_oriented (i₀ : I) (rest : List I) (σ : I → Bool)
    (hord : IsColumnOrder (i₀ :: rest)) :
    IsTour (orientedAnchor i₀ σ) (orientedTail i₀ rest σ) := by
  have hmap : (rest.map fun i => (i, σ i)).map Prod.fst = rest := by
    rw [List.map_map]
    simp [Function.comp_def]
  have hord' : IsColumnOrder (i₀ :: (rest.map fun i => (i, σ i)).map Prod.fst) := by
    simpa [hmap] using hord
  exact isTour_of_pairs i₀ (σ i₀) (rest.map fun i => (i, σ i)) hord'

end ColumnOrders

section CyclicCompatibility

variable {V : Type*}

/-- Two lists are cyclic rotations of each other. -/
def IsCyclicRotation (l₁ l₂ : List V) : Prop :=
  ∃ p q : List V, l₁ = p ++ q ∧ l₂ = q ++ p

theorem IsCyclicRotation.refl (l : List V) : IsCyclicRotation l l :=
  ⟨[], l, rfl, by simp⟩

theorem IsCyclicRotation.symm {l₁ l₂ : List V} (h : IsCyclicRotation l₁ l₂) :
    IsCyclicRotation l₂ l₁ := by
  rcases h with ⟨p, q, rfl, rfl⟩
  exact ⟨q, p, rfl, rfl⟩

theorem IsCyclicRotation.trans {l₁ l₂ l₃ : List V}
    (h₁ : IsCyclicRotation l₁ l₂) (h₂ : IsCyclicRotation l₂ l₃) :
    IsCyclicRotation l₁ l₃ := by
  rcases h₁ with ⟨p₁, q₁, rfl, hq₁⟩
  rcases h₂ with ⟨p₂, q₂, hp₂, rfl⟩
  have heq : q₁ ++ p₁ = p₂ ++ q₂ := hq₁.symm.trans hp₂
  rw [List.append_eq_append_iff] at heq
  rcases heq with ⟨m, hm₁, hm₂⟩ | ⟨m, hm₁, hm₂⟩
  · subst hm₁; subst hm₂
    exact ⟨m, q₂ ++ q₁, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  · subst hm₁; subst hm₂
    exact ⟨p₁ ++ p₂, m, by simp [List.append_assoc], by simp [List.append_assoc]⟩

theorem IsCyclicRotation.reverse {l₁ l₂ : List V} (h : IsCyclicRotation l₁ l₂) :
    IsCyclicRotation l₁.reverse l₂.reverse := by
  rcases h with ⟨p, q, rfl, rfl⟩
  exact ⟨q.reverse, p.reverse, by simp, by simp⟩

theorem isCyclicRotation_rotate (l : List V) (k : ℕ) :
    IsCyclicRotation (l.rotate k) l := by
  refine ⟨l.drop (k % l.length), l.take (k % l.length), ?_, ?_⟩
  · rw [List.rotate_eq_drop_append_take_mod]
  · rw [List.take_append_drop]

/-- Cyclic rotation keeps the cost of a closed tour equal for all real edge costs. -/
theorem pathCost_of_cyclicRotation (c : V → V → ℝ) {a b : V} {xs ys : List V}
    (h : IsCyclicRotation (a :: xs) (b :: ys)) :
    pathCost c a xs a = pathCost c b ys b := by
  rcases h with ⟨p, q, hp, hq⟩
  cases p with
  | nil =>
    simp only [List.nil_append, List.append_nil] at hp hq
    have heq : a :: xs = b :: ys := hp.trans hq.symm
    cases heq
    rfl
  | cons a' p' =>
    cases q with
    | nil =>
      simp only [List.nil_append, List.append_nil] at hp hq
      have heq : a :: xs = b :: ys := hp.trans hq.symm
      cases heq
      rfl
    | cons b' q' =>
      simp only [List.cons_append, List.cons.injEq] at hp hq
      rcases hp with ⟨rfl, rfl⟩
      rcases hq with ⟨rfl, rfl⟩
      exact SelectedCutTours.rotate_cost c a b p' q'

/-- Reversal of the full vertex cycle keeps the cost of a closed tour equal for symmetric costs. -/
theorem pathCost_of_reverse_list (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u)
    {a b : V} {xs ys : List V} (h : a :: xs = (b :: ys).reverse) :
    pathCost c a xs a = pathCost c b ys b := by
  have hrot : IsCyclicRotation (a :: xs) (b :: ys.reverse) := by
    refine ⟨ys.reverse, [b], ?_, ?_⟩
    · simpa [List.reverse_cons] using h
    · simp
  rw [pathCost_of_cyclicRotation c hrot]
  exact (TSPRealTours.pathCost_reverse c hs b ys b).symm

variable {I : Type*}

theorem isCyclicRotation_orientedVertices {cols₁ cols₂ : List I}
    (h : IsCyclicRotation cols₁ cols₂) (σ : I → Bool) :
    IsCyclicRotation (orientedVertices cols₁ σ) (orientedVertices cols₂ σ) := by
  rcases h with ⟨p, q, rfl, rfl⟩
  exact ⟨orientedVertices p σ, orientedVertices q σ,
    orientedVertices_append p q σ, orientedVertices_append q p σ⟩

/-- A compatible tour visits the pairs in the specified cyclic order. It can start at each vertex and use either direction. -/
def IsCompatibleTour (cols : List I) (a : I × Bool) (xs : List (I × Bool)) : Prop :=
  IsTour a xs ∧
    ∃ σ : I → Bool,
      IsCyclicRotation (a :: xs) (orientedVertices cols σ) ∨
      IsCyclicRotation (a :: xs) (orientedVertices cols.reverse σ)

theorem isCompatibleTour_reverse (cols : List I) (a : I × Bool) (xs : List (I × Bool)) :
    IsCompatibleTour cols.reverse a xs ↔ IsCompatibleTour cols a xs := by
  constructor
  · rintro ⟨ht, σ, h | h⟩
    · exact ⟨ht, σ, Or.inr h⟩
    · rw [List.reverse_reverse] at h
      exact ⟨ht, σ, Or.inl h⟩
  · rintro ⟨ht, σ, h | h⟩
    · refine ⟨ht, σ, Or.inr ?_⟩
      simpa using h
    · exact ⟨ht, σ, Or.inl h⟩

theorem isCompatibleTour_of_cyclicRotation {cols₁ cols₂ : List I}
    (hrot : IsCyclicRotation cols₁ cols₂) (a : I × Bool) (xs : List (I × Bool)) :
    IsCompatibleTour cols₁ a xs ↔ IsCompatibleTour cols₂ a xs := by
  constructor
  · rintro ⟨ht, σ, h | h⟩
    · exact ⟨ht, σ, Or.inl (h.trans (isCyclicRotation_orientedVertices hrot σ))⟩
    · exact ⟨ht, σ, Or.inr (h.trans (isCyclicRotation_orientedVertices hrot.reverse σ))⟩
  · rintro ⟨ht, σ, h | h⟩
    · exact ⟨ht, σ, Or.inl (h.trans (isCyclicRotation_orientedVertices hrot.symm σ))⟩
    · exact ⟨ht, σ, Or.inr (h.trans (isCyclicRotation_orientedVertices hrot.symm.reverse σ))⟩

theorem isCompatibleTour_rotate (cols : List I) (k : ℕ) (a : I × Bool) (xs : List (I × Bool)) :
    IsCompatibleTour (cols.rotate k) a xs ↔ IsCompatibleTour cols a xs :=
  isCompatibleTour_of_cyclicRotation (isCyclicRotation_rotate cols k) a xs

theorem isCompatibleTour_oriented (i₀ : I) (rest : List I) (σ : I → Bool)
    (hord : IsColumnOrder (i₀ :: rest)) :
    IsCompatibleTour (i₀ :: rest) (orientedAnchor i₀ σ) (orientedTail i₀ rest σ) := by
  refine ⟨isTour_oriented i₀ rest σ hord, σ, Or.inl ?_⟩
  exact IsCyclicRotation.refl _

/-- Each compatible tour has the cost of a canonical tour with a suitable orientation vector. -/
theorem exists_orient_eq_pathCost_of_compatible (c : (I × Bool) → (I × Bool) → ℝ)
    (hs : ∀ u v, c u v = c v u) (i₀ : I) (rest : List I)
    {a : I × Bool} {xs : List (I × Bool)}
    (hc : IsCompatibleTour (i₀ :: rest) a xs) :
    ∃ σ : I → Bool, pathCost c a xs a = orientedTourCost c i₀ rest σ := by
  rcases hc with ⟨_, σ, hfwd | hrev⟩
  · refine ⟨σ, ?_⟩
    exact pathCost_of_cyclicRotation c hfwd
  · refine ⟨fun i => !(σ i), ?_⟩
    have hrev_eq :
        orientedVertices (i₀ :: rest).reverse σ =
          (orientedAnchor i₀ (fun i => !(σ i)) :: orientedTail i₀ rest (fun i => !(σ i))).reverse := by
      change orientedVertices (i₀ :: rest).reverse σ =
        (orientedVertices (i₀ :: rest) (fun i => !(σ i))).reverse
      rw [orientedVertices_reverse]
      have hnot : (fun i => !!(σ i)) = σ := by
        funext i
        exact Bool.not_not (σ i)
      rw [hnot]
    cases hlist : orientedVertices (i₀ :: rest).reverse σ with
    | nil =>
      rw [hlist] at hrev_eq
      have hlen := congrArg List.length hrev_eq
      simp at hlen
    | cons b ys =>
      rw [hlist] at hrev hrev_eq
      rw [pathCost_of_cyclicRotation c hrev]
      exact pathCost_of_reverse_list c hs hrev_eq

end CyclicCompatibility

section MinPlusRecurrence

variable {I : Type*} {α : Type*}

/-- Select one of two recurrence state values by column orientation. -/
def pickState (st : α × α) : Bool → α
  | false => st.1
  | true => st.2

/-- Exact two-state min-plus update from column `u` to column `v`.
State `1` is for orientation `false` and state `2` is for orientation `true`. -/
def dpStep [Add α] [Min α] (c : (I × Bool) → (I × Bool) → α)
    (u v : I) (st : α × α) : α × α :=
  (min (st.1 + c (u, true) (v, false)) (st.2 + c (u, false) (v, false)) +
      c (v, false) (v, true),
   min (st.1 + c (u, true) (v, true)) (st.2 + c (u, false) (v, true)) +
      c (v, true) (v, false))

/-- Fold the two-state recurrence left to right along the tail columns. -/
def dpFold [Add α] [Min α] (c : (I × Bool) → (I × Bool) → α)
    (u : I) (st : α × α) (tail : List I) : I × (α × α) :=
  tail.foldl (fun acc v => (v, dpStep c acc.1 v acc.2)) (u, st)

/-- Minimum cycle cost for first orientation `b₀`. -/
def dpFixedStart [Add α] [Min α] (c : (I × Bool) → (I × Bool) → α)
    (i₀ : I) (rest : List I) (b₀ : Bool) : α :=
  match rest with
  | [] => c (i₀, b₀) (i₀, !b₀) + c (i₀, !b₀) (i₀, b₀)
  | i₁ :: tail =>
    let base := c (i₀, b₀) (i₀, !b₀)
    let initF := base + c (i₀, !b₀) (i₁, false) + c (i₁, false) (i₁, true)
    let initT := base + c (i₀, !b₀) (i₁, true) + c (i₁, true) (i₁, false)
    let res := dpFold c i₁ (initF, initT) tail
    min (res.2.1 + c (res.1, true) (i₀, b₀)) (res.2.2 + c (res.1, false) (i₀, b₀))

/-- The minimum cycle cost for all pair orientations of `i₀ :: rest`. -/
def dpMinCost [Add α] [Min α] (c : (I × Bool) → (I × Bool) → α)
    (i₀ : I) (rest : List I) : α :=
  min (dpFixedStart c i₀ rest false) (dpFixedStart c i₀ rest true)

/-- Exact minimum cost of a closed cycle on a nonempty column list. -/
def dpMinCostList [Add α] [Min α] (c : (I × Bool) → (I × Bool) → α) :
    (cols : List I) → cols ≠ [] → α
  | [], h => False.elim (h rfl)
  | i₀ :: rest, _ => dpMinCost c i₀ rest

/-- Recurrence state that holds a path cost and a reversed prefix of orientations. -/
structure DPState (α : Type*) where
  cost : α
  revOrient : List Bool
deriving DecidableEq, Repr

/-- Select the state with the smaller cost. -/
def pickBest [LinearOrder α] (a b : DPState α) : DPState α :=
  if a.cost ≤ b.cost then a else b

/-- Two-state min-plus update that records witness orientations. -/
def dpWitStep [Add α] [LinearOrder α]
    (c : (I × Bool) → (I × Bool) → α) (u v : I)
    (st : DPState α × DPState α) : DPState α × DPState α :=
  let bestF := pickBest
    { cost := st.1.cost + c (u, true) (v, false), revOrient := false :: st.1.revOrient }
    { cost := st.2.cost + c (u, false) (v, false), revOrient := false :: st.2.revOrient }
  let bestT := pickBest
    { cost := st.1.cost + c (u, true) (v, true), revOrient := true :: st.1.revOrient }
    { cost := st.2.cost + c (u, false) (v, true), revOrient := true :: st.2.revOrient }
  ({ bestF with cost := bestF.cost + c (v, false) (v, true) },
   { bestT with cost := bestT.cost + c (v, true) (v, false) })

/-- Fold the witness two-state update left to right. -/
def dpWitFold [Add α] [LinearOrder α]
    (c : (I × Bool) → (I × Bool) → α) (u : I)
    (st : DPState α × DPState α) (tail : List I) : I × (DPState α × DPState α) :=
  tail.foldl (fun acc v => (v, dpWitStep c acc.1 v acc.2)) (u, st)

/-- The recurrence returns a minimum cost and the orientations that give that cost. -/
structure SolveResult (α : Type*) where
  cost : α
  startOrient : Bool
  restOrient : List Bool
deriving DecidableEq, Repr

/-- Anchor vertex of the witness tour from a solver result. -/
def SolveResult.anchor (r : SolveResult α) (i₀ : I) : I × Bool :=
  (i₀, r.startOrient)

/-- Tail vertices of the witness tour from a solver result. -/
def SolveResult.tail (r : SolveResult α) (i₀ : I) (rest : List I) : List (I × Bool) :=
  (i₀, !r.startOrient) :: orientedVerticesOfPairs (rest.zip r.restOrient)

/-- Full orientation list aligned with `i₀ :: rest`. -/
def SolveResult.orientList (r : SolveResult α) : List Bool :=
  r.startOrient :: r.restOrient

/-- Solve the cycle of pairs for fixed start orientation `b₀`. -/
def dpSolveFixedStart [Add α] [LinearOrder α]
    (c : (I × Bool) → (I × Bool) → α) (i₀ : I) (rest : List I) (b₀ : Bool) :
    SolveResult α :=
  match rest with
  | [] =>
    { cost := c (i₀, b₀) (i₀, !b₀) + c (i₀, !b₀) (i₀, b₀)
      startOrient := b₀
      restOrient := [] }
  | i₁ :: tail =>
    let base := c (i₀, b₀) (i₀, !b₀)
    let initF : DPState α :=
      { cost := base + c (i₀, !b₀) (i₁, false) + c (i₁, false) (i₁, true)
        revOrient := [false] }
    let initT : DPState α :=
      { cost := base + c (i₀, !b₀) (i₁, true) + c (i₁, true) (i₁, false)
        revOrient := [true] }
    let res := dpWitFold c i₁ (initF, initT) tail
    let closeF : DPState α :=
      { cost := res.2.1.cost + c (res.1, true) (i₀, b₀), revOrient := res.2.1.revOrient }
    let closeT : DPState α :=
      { cost := res.2.2.cost + c (res.1, false) (i₀, b₀), revOrient := res.2.2.revOrient }
    let best := pickBest closeF closeT
    { cost := best.cost
      startOrient := b₀
      restOrient := best.revOrient.reverse }

/-- Compare the costs for the two start orientations. Return a minimum and the witness. -/
def dpSolve [Add α] [LinearOrder α]
    (c : (I × Bool) → (I × Bool) → α) (i₀ : I) (rest : List I) : SolveResult α :=
  let rF := dpSolveFixedStart c i₀ rest false
  let rT := dpSolveFixedStart c i₀ rest true
  if rF.cost ≤ rT.cost then rF else rT

/-- Sum of inter-column and intra-pair edge costs along `ps`, after `(u, b_u)`. -/
def tailCostPairs [Add α] [Zero α] (c : (I × Bool) → (I × Bool) → α)
    (u : I) (b_u : Bool) : List (I × Bool) → α
  | [] => 0
  | (v, b_v) :: ps =>
    c (u, !b_u) (v, b_v) + c (v, b_v) (v, !b_v) + tailCostPairs c v b_v ps

/-- Last oriented column pair along `(u, b_u) :: ps`. -/
def lastPair (u : I) (b_u : Bool) : List (I × Bool) → I × Bool
  | [] => (u, b_u)
  | (v, b_v) :: ps => lastPair v b_v ps

/-- Algebraic cost of the closed cycle for `(i₀, b₀) :: ps`, with the return edge. -/
def cycleCostPairs [Add α] [Zero α] (c : (I × Bool) → (I × Bool) → α)
    (i₀ : I) (b₀ : Bool) (ps : List (I × Bool)) : α :=
  let last := lastPair i₀ b₀ ps
  c (i₀, b₀) (i₀, !b₀) + tailCostPairs c i₀ b₀ ps + c (last.1, !last.2) (i₀, b₀)

theorem lastPair_snoc (u : I) (b_u : Bool) (ps : List (I × Bool)) (v : I) (b_v : Bool) :
    lastPair u b_u (ps ++ [(v, b_v)]) = (v, b_v) := by
  induction ps generalizing u b_u with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨w, b_w⟩
    exact ih w b_w

theorem tailCostPairs_snoc [AddMonoid α] (c : (I × Bool) → (I × Bool) → α)
    (u : I) (b_u : Bool) (ps : List (I × Bool)) (v : I) (b_v : Bool) :
    tailCostPairs c u b_u (ps ++ [(v, b_v)]) =
      tailCostPairs c u b_u ps +
        c ((lastPair u b_u ps).1, !(lastPair u b_u ps).2) (v, b_v) +
        c (v, b_v) (v, !b_v) := by
  induction ps generalizing u b_u with
  | nil =>
    simp [tailCostPairs, lastPair]
  | cons p ps ih =>
    rcases p with ⟨w, b_w⟩
    simp only [List.cons_append, tailCostPairs, lastPair, ih w b_w, add_assoc]

section OrderedRecurrence

variable [AddCommMonoid α] [LinearOrder α]

omit [AddCommMonoid α] in
theorem pickBest_cost (a b : DPState α) :
    (pickBest a b).cost = min a.cost b.cost := by
  unfold pickBest
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

theorem dpWitStep_cost (c : (I × Bool) → (I × Bool) → α) (u v : I)
    (st : DPState α × DPState α) :
    ((dpWitStep c u v st).1.cost, (dpWitStep c u v st).2.cost) =
      dpStep c u v (st.1.cost, st.2.cost) := by
  simp [dpWitStep, dpStep, pickBest_cost]

theorem dpWitFold_cost (c : (I × Bool) → (I × Bool) → α) (u : I)
    (st : DPState α × DPState α) (tail : List I) :
    let res := dpWitFold c u st tail
    (res.1, (res.2.1.cost, res.2.2.cost)) = dpFold c u (st.1.cost, st.2.cost) tail := by
  induction tail generalizing u st with
  | nil => rfl
  | cons v vs ih =>
    simp only [dpWitFold, dpFold, List.foldl_cons]
    have hstep := dpWitStep_cost c u v st
    have h1 : (dpWitStep c u v st).1.cost = (dpStep c u v (st.1.cost, st.2.cost)).1 :=
      congrArg Prod.fst hstep
    have h2 : (dpWitStep c u v st).2.cost = (dpStep c u v (st.1.cost, st.2.cost)).2 :=
      congrArg Prod.snd hstep
    simpa [dpWitFold, dpFold, h1, h2] using ih v (dpWitStep c u v st)

theorem dpSolveFixedStart_cost (c : (I × Bool) → (I × Bool) → α)
    (i₀ : I) (rest : List I) (b₀ : Bool) :
    (dpSolveFixedStart c i₀ rest b₀).cost = dpFixedStart c i₀ rest b₀ := by
  cases rest with
  | nil => rfl
  | cons i₁ tail =>
    simp only [dpSolveFixedStart, dpFixedStart, pickBest_cost]
    have hfold := dpWitFold_cost c i₁
      ({ cost := c (i₀, b₀) (i₀, !b₀) + c (i₀, !b₀) (i₁, false) + c (i₁, false) (i₁, true),
         revOrient := [false] },
       { cost := c (i₀, b₀) (i₀, !b₀) + c (i₀, !b₀) (i₁, true) + c (i₁, true) (i₁, false),
         revOrient := [true] }) tail
    have hfst : (dpWitFold c i₁ _ tail).1 = (dpFold c i₁ _ tail).1 := congrArg Prod.fst hfold
    have hsnd1 : (dpWitFold c i₁ _ tail).2.1.cost = (dpFold c i₁ _ tail).2.1 :=
      congrArg (fun p => p.2.1) hfold
    have hsnd2 : (dpWitFold c i₁ _ tail).2.2.cost = (dpFold c i₁ _ tail).2.2 :=
      congrArg (fun p => p.2.2) hfold
    rw [hfst, hsnd1, hsnd2]

theorem dpSolve_cost (c : (I × Bool) → (I × Bool) → α) (i₀ : I) (rest : List I) :
    (dpSolve c i₀ rest).cost = dpMinCost c i₀ rest := by
  unfold dpSolve dpMinCost
  dsimp only
  split_ifs with h
  · rw [dpSolveFixedStart_cost, dpSolveFixedStart_cost] at h
    rw [dpSolveFixedStart_cost]
    exact (min_eq_left h).symm
  · rw [dpSolveFixedStart_cost, dpSolveFixedStart_cost] at h
    rw [dpSolveFixedStart_cost]
    exact (min_eq_right (le_of_not_ge h)).symm

private theorem pickState_dpStep_le [IsOrderedAddMonoid α] (c : (I × Bool) → (I × Bool) → α)
    (u v : I) (st : α × α) (b_u b_v : Bool) :
    pickState (dpStep c u v st) b_v ≤
      pickState st b_u + c (u, !b_u) (v, b_v) + c (v, b_v) (v, !b_v) := by
  cases b_u <;> cases b_v <;> simp only [pickState, dpStep, Bool.not_false, Bool.not_true]
  · exact add_le_add_right (min_le_left _ _) _
  · exact add_le_add_right (min_le_left _ _) _
  · exact add_le_add_right (min_le_right _ _) _
  · exact add_le_add_right (min_le_right _ _) _

/-- The two-state fold gives a lower bound for each orientation list. -/
theorem dpFold_le [IsOrderedAddMonoid α] (c : (I × Bool) → (I × Bool) → α) (u : I) (st : α × α)
    (tail : List I) (b_u : Bool) (bs : List Bool) (hlen : bs.length = tail.length) :
    let res := dpFold c u st tail
    let last := lastPair u b_u (tail.zip bs)
    res.1 = last.1 ∧
      pickState res.2 last.2 ≤ pickState st b_u + tailCostPairs c u b_u (tail.zip bs) := by
  induction tail generalizing u st b_u bs with
  | nil =>
    cases bs with
    | nil =>
      simp [dpFold, lastPair, tailCostPairs]
    | cons _ _ =>
      simp at hlen
  | cons v vs ih =>
    cases bs with
    | nil =>
      simp at hlen
    | cons b_v bs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [dpFold, List.foldl_cons, List.zip_cons_cons, lastPair, tailCostPairs]
      have hrec := ih v (dpStep c u v st) b_v bs' hlen
      refine ⟨hrec.1, ?_⟩
      have hstep := pickState_dpStep_le c u v st b_u b_v
      calc
        pickState (dpFold c v (dpStep c u v st) vs).2 (lastPair v b_v (vs.zip bs')).2
          ≤ pickState (dpStep c u v st) b_v + tailCostPairs c v b_v (vs.zip bs') := hrec.2
        _ ≤ (pickState st b_u + c (u, !b_u) (v, b_v) + c (v, b_v) (v, !b_v)) +
              tailCostPairs c v b_v (vs.zip bs') := add_le_add_right hstep _
        _ = pickState st b_u +
              (c (u, !b_u) (v, b_v) + c (v, b_v) (v, !b_v) +
                tailCostPairs c v b_v (vs.zip bs')) := by
              simp only [add_assoc]

/-- Lower bound for fixed start orientation `b₀`, with the return edge. -/
theorem dpFixedStart_le [IsOrderedAddMonoid α] (c : (I × Bool) → (I × Bool) → α) (i₀ : I)
    (rest : List I) (b₀ : Bool) (bs : List Bool) (hlen : bs.length = rest.length) :
    dpFixedStart c i₀ rest b₀ ≤ cycleCostPairs c i₀ b₀ (rest.zip bs) := by
  cases rest with
  | nil =>
    cases bs with
    | nil =>
      simp [dpFixedStart, cycleCostPairs, tailCostPairs, lastPair]
    | cons _ _ =>
      simp at hlen
  | cons i₁ tail =>
    cases bs with
    | nil =>
      simp at hlen
    | cons b₁ bs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      set initF := c (i₀, b₀) (i₀, !b₀) + c (i₀, !b₀) (i₁, false) + c (i₁, false) (i₁, true)
      set initT := c (i₀, b₀) (i₀, !b₀) + c (i₀, !b₀) (i₁, true) + c (i₁, true) (i₁, false)
      have hfold := dpFold_le c i₁ (initF, initT) tail b₁ bs' hlen
      set res := dpFold c i₁ (initF, initT) tail
      set last := lastPair i₁ b₁ (tail.zip bs')
      have hclose :
          dpFixedStart c i₀ (i₁ :: tail) b₀ ≤
            pickState res.2 last.2 + c (res.1, !last.2) (i₀, b₀) := by
        cases hlast : last.2
        · dsimp only [dpFixedStart, res, initF, initT, pickState, Bool.not_false]
          exact min_le_left _ _
        · dsimp only [dpFixedStart, res, initF, initT, pickState, Bool.not_true]
          exact min_le_right _ _
      have hinit :
          pickState (initF, initT) b₁ =
            c (i₀, b₀) (i₀, !b₀) + c (i₀, !b₀) (i₁, b₁) + c (i₁, b₁) (i₁, !b₁) := by
        cases b₁ <;> rfl
      calc
        dpFixedStart c i₀ (i₁ :: tail) b₀
          ≤ pickState res.2 last.2 + c (res.1, !last.2) (i₀, b₀) := hclose
        _ ≤ (pickState (initF, initT) b₁ + tailCostPairs c i₁ b₁ (tail.zip bs')) +
              c (res.1, !last.2) (i₀, b₀) := add_le_add_right hfold.2 _
        _ = cycleCostPairs c i₀ b₀ ((i₁ :: tail).zip (b₁ :: bs')) := by
              rw [hinit, hfold.1]
              simp only [cycleCostPairs, List.zip_cons_cons, tailCostPairs, lastPair, last,
                add_assoc]

/-- The lower bound applies to all orientation choices. -/
theorem dpMinCost_le_cycleCostPairs [IsOrderedAddMonoid α] (c : (I × Bool) → (I × Bool) → α)
    (i₀ : I) (rest : List I) (b₀ : Bool) (bs : List Bool) (hlen : bs.length = rest.length) :
    dpMinCost c i₀ rest ≤ cycleCostPairs c i₀ b₀ (rest.zip bs) := by
  cases b₀
  · exact le_trans (min_le_left _ _) (dpFixedStart_le c i₀ rest false bs hlen)
  · exact le_trans (min_le_right _ _) (dpFixedStart_le c i₀ rest true bs hlen)

/-- Validity invariant of a witness state after columns `pref`, at `(u, b_u)`. -/
private def ValidWitState (c : (I × Bool) → (I × Bool) → α)
    (i₀ : I) (b₀ : Bool) (pref : List I) (u : I) (b_u : Bool) (s : DPState α) : Prop :=
  s.revOrient.length = pref.length ∧
    lastPair i₀ b₀ (pref.zip s.revOrient.reverse) = (u, b_u) ∧
    s.cost = c (i₀, b₀) (i₀, !b₀) + tailCostPairs c i₀ b₀ (pref.zip s.revOrient.reverse)

omit [LinearOrder α] in
private theorem validWitState_extend (c : (I × Bool) → (I × Bool) → α)
    {i₀ u v : I} {b₀ b_u b_v : Bool} {pref : List I} {s : DPState α}
    (hs : ValidWitState c i₀ b₀ pref u b_u s) :
    ValidWitState c i₀ b₀ (pref ++ [v]) v b_v
      { cost := s.cost + c (u, !b_u) (v, b_v) + c (v, b_v) (v, !b_v)
        revOrient := b_v :: s.revOrient } := by
  rcases hs with ⟨hlen, hlast, hcost⟩
  have hrev_len : s.revOrient.reverse.length = pref.length := by
    simpa using hlen
  have hzip :
      (pref ++ [v]).zip (b_v :: s.revOrient).reverse =
        pref.zip s.revOrient.reverse ++ [(v, b_v)] := by
    rw [List.reverse_cons, List.zip_append hrev_len.symm]
    rfl
  refine ⟨by simp [hlen], ?_, ?_⟩
  · rw [hzip, lastPair_snoc]
  · rw [hzip, tailCostPairs_snoc, hlast, hcost]
    simp only [add_assoc]

private theorem dpWitStep_valid (c : (I × Bool) → (I × Bool) → α)
    {i₀ u v : I} {b₀ : Bool} {pref : List I} {st : DPState α × DPState α}
    (hF : ValidWitState c i₀ b₀ pref u false st.1)
    (hT : ValidWitState c i₀ b₀ pref u true st.2) :
    ValidWitState c i₀ b₀ (pref ++ [v]) v false (dpWitStep c u v st).1 ∧
    ValidWitState c i₀ b₀ (pref ++ [v]) v true (dpWitStep c u v st).2 := by
  constructor
  · dsimp only [dpWitStep, pickBest]
    split_ifs
    · exact validWitState_extend c (v := v) (b_v := false) hF
    · exact validWitState_extend c (v := v) (b_v := false) hT
  · dsimp only [dpWitStep, pickBest]
    split_ifs
    · exact validWitState_extend c (v := v) (b_v := true) hF
    · exact validWitState_extend c (v := v) (b_v := true) hT

private theorem dpWitFold_valid (c : (I × Bool) → (I × Bool) → α)
    (i₀ : I) (b₀ : Bool) (pref : List I) (u : I)
    (st : DPState α × DPState α) (tail : List I)
    (hF : ValidWitState c i₀ b₀ pref u false st.1)
    (hT : ValidWitState c i₀ b₀ pref u true st.2) :
    let res := dpWitFold c u st tail
    ValidWitState c i₀ b₀ (pref ++ tail) res.1 false res.2.1 ∧
    ValidWitState c i₀ b₀ (pref ++ tail) res.1 true res.2.2 := by
  induction tail generalizing pref u st with
  | nil =>
    simpa [dpWitFold] using And.intro hF hT
  | cons v vs ih =>
    simp only [dpWitFold, List.foldl_cons]
    have hnext := dpWitStep_valid c (v := v) hF hT
    have hrec := ih (pref ++ [v]) v (dpWitStep c u v st) hnext.1 hnext.2
    simpa [dpWitFold, List.append_assoc] using hrec

/-- Witness length and exact algebraic cycle cost for fixed start orientation `b₀`. -/
theorem dpSolveFixedStart_valid (c : (I × Bool) → (I × Bool) → α)
    (i₀ : I) (rest : List I) (b₀ : Bool) :
    let r := dpSolveFixedStart c i₀ rest b₀
    r.startOrient = b₀ ∧
      r.restOrient.length = rest.length ∧
      r.cost = cycleCostPairs c i₀ b₀ (rest.zip r.restOrient) := by
  cases rest with
  | nil =>
    simp [dpSolveFixedStart, cycleCostPairs, tailCostPairs, lastPair]
  | cons i₁ tail =>
    set base := c (i₀, b₀) (i₀, !b₀)
    set initF : DPState α :=
      { cost := base + c (i₀, !b₀) (i₁, false) + c (i₁, false) (i₁, true)
        revOrient := [false] }
    set initT : DPState α :=
      { cost := base + c (i₀, !b₀) (i₁, true) + c (i₁, true) (i₁, false)
        revOrient := [true] }
    have hinitF : ValidWitState c i₀ b₀ [i₁] i₁ false initF := by
      refine ⟨rfl, rfl, ?_⟩
      simp [initF, base, tailCostPairs, add_assoc]
    have hinitT : ValidWitState c i₀ b₀ [i₁] i₁ true initT := by
      refine ⟨rfl, rfl, ?_⟩
      simp [initT, base, tailCostPairs, add_assoc]
    have hfold := dpWitFold_valid c i₀ b₀ [i₁] i₁ (initF, initT) tail hinitF hinitT
    rcases hfold with ⟨⟨hFlen, hFlast, hFcost⟩, ⟨hTlen, hTlast, hTcost⟩⟩
    simp only [List.cons_append, List.nil_append] at hFlen hFlast hFcost hTlen hTlast hTcost
    dsimp only [dpSolveFixedStart, pickBest]
    split_ifs
    · refine ⟨rfl, by simpa using hFlen, ?_⟩
      change (dpWitFold c i₁ (initF, initT) tail).2.1.cost +
          c ((dpWitFold c i₁ (initF, initT) tail).1, true) (i₀, b₀) =
        cycleCostPairs c i₀ b₀ ((i₁ :: tail).zip (dpWitFold c i₁ (initF, initT) tail).2.1.revOrient.reverse)
      unfold cycleCostPairs
      rw [hFlast, hFcost]
      rfl
    · refine ⟨rfl, by simpa using hTlen, ?_⟩
      change (dpWitFold c i₁ (initF, initT) tail).2.2.cost +
          c ((dpWitFold c i₁ (initF, initT) tail).1, false) (i₀, b₀) =
        cycleCostPairs c i₀ b₀ ((i₁ :: tail).zip (dpWitFold c i₁ (initF, initT) tail).2.2.revOrient.reverse)
      unfold cycleCostPairs
      rw [hTlast, hTcost]
      rfl

/-- Witness length and exact algebraic cycle cost for `dpSolve`. -/
theorem dpSolve_valid (c : (I × Bool) → (I × Bool) → α) (i₀ : I) (rest : List I) :
    let r := dpSolve c i₀ rest
    r.restOrient.length = rest.length ∧
      r.cost = cycleCostPairs c i₀ r.startOrient (rest.zip r.restOrient) := by
  have hF := dpSolveFixedStart_valid c i₀ rest false
  have hT := dpSolveFixedStart_valid c i₀ rest true
  dsimp only at hF hT
  unfold dpSolve
  dsimp only
  split_ifs
  · exact ⟨hF.2.1, by simpa [hF.1] using hF.2.2⟩
  · exact ⟨hT.2.1, by simpa [hT.1] using hT.2.2⟩

end OrderedRecurrence

section CostHomomorphism

variable {β : Type*}
variable [AddCommMonoid α] [LinearOrder α]
variable [AddCommMonoid β] [LinearOrder β]

private def mapDPState (f : α → β) (s : DPState α) : DPState β :=
  { cost := f s.cost, revOrient := s.revOrient }

private def mapSolveResult (f : α → β) (r : SolveResult α) : SolveResult β :=
  { cost := f r.cost, startOrient := r.startOrient, restOrient := r.restOrient }

omit [AddCommMonoid α] [AddCommMonoid β] in
private theorem pickBest_map (f : α → β) (hf_le : ∀ x y, f x ≤ f y ↔ x ≤ y)
    (a b : DPState α) :
    pickBest (mapDPState f a) (mapDPState f b) = mapDPState f (pickBest a b) := by
  unfold pickBest mapDPState
  by_cases h : a.cost ≤ b.cost
  · simp [h, (hf_le _ _).mpr h]
  · have h' : ¬ f a.cost ≤ f b.cost := fun hf => h ((hf_le _ _).mp hf)
    simp [h, h']

private theorem dpWitStep_map (f : α → β)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_le : ∀ x y, f x ≤ f y ↔ x ≤ y)
    (c : (I × Bool) → (I × Bool) → α) (u v : I) (st : DPState α × DPState α) :
    dpWitStep (fun x y => f (c x y)) u v (mapDPState f st.1, mapDPState f st.2) =
      (mapDPState f (dpWitStep c u v st).1, mapDPState f (dpWitStep c u v st).2) := by
  unfold dpWitStep
  have hF :
      pickBest
        { cost := f st.1.cost + f (c (u, true) (v, false)), revOrient := false :: st.1.revOrient }
        { cost := f st.2.cost + f (c (u, false) (v, false)), revOrient := false :: st.2.revOrient } =
      mapDPState f (pickBest
        { cost := st.1.cost + c (u, true) (v, false), revOrient := false :: st.1.revOrient }
        { cost := st.2.cost + c (u, false) (v, false), revOrient := false :: st.2.revOrient }) := by
    rw [← pickBest_map f hf_le]
    simp [mapDPState, hf_add]
  have hT :
      pickBest
        { cost := f st.1.cost + f (c (u, true) (v, true)), revOrient := true :: st.1.revOrient }
        { cost := f st.2.cost + f (c (u, false) (v, true)), revOrient := true :: st.2.revOrient } =
      mapDPState f (pickBest
        { cost := st.1.cost + c (u, true) (v, true), revOrient := true :: st.1.revOrient }
        { cost := st.2.cost + c (u, false) (v, true), revOrient := true :: st.2.revOrient }) := by
    rw [← pickBest_map f hf_le]
    simp [mapDPState, hf_add]
  simp only [mapDPState, hF, hT, hf_add]

private theorem dpWitFold_map (f : α → β)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_le : ∀ x y, f x ≤ f y ↔ x ≤ y)
    (c : (I × Bool) → (I × Bool) → α) (u : I)
    (st : DPState α × DPState α) (tail : List I) :
    dpWitFold (fun x y => f (c x y)) u (mapDPState f st.1, mapDPState f st.2) tail =
      let res := dpWitFold c u st tail
      (res.1, (mapDPState f res.2.1, mapDPState f res.2.2)) := by
  induction tail generalizing u st with
  | nil => rfl
  | cons v vs ih =>
    simp only [dpWitFold, List.foldl_cons]
    rw [dpWitStep_map f hf_add hf_le]
    exact ih v (dpWitStep c u v st)

private theorem dpSolveFixedStart_map (f : α → β)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_le : ∀ x y, f x ≤ f y ↔ x ≤ y)
    (c : (I × Bool) → (I × Bool) → α) (i₀ : I) (rest : List I) (b₀ : Bool) :
    dpSolveFixedStart (fun x y => f (c x y)) i₀ rest b₀ =
      mapSolveResult f (dpSolveFixedStart c i₀ rest b₀) := by
  cases rest with
  | nil =>
    simp [dpSolveFixedStart, mapSolveResult, hf_add]
  | cons i₁ tail =>
    simp only [dpSolveFixedStart]
    set initF : DPState α :=
      { cost := c (i₀, b₀) (i₀, !b₀) + c (i₀, !b₀) (i₁, false) + c (i₁, false) (i₁, true)
        revOrient := [false] }
    set initT : DPState α :=
      { cost := c (i₀, b₀) (i₀, !b₀) + c (i₀, !b₀) (i₁, true) + c (i₁, true) (i₁, false)
        revOrient := [true] }
    have hinitF :
        ({ cost := f (c (i₀, b₀) (i₀, !b₀)) + f (c (i₀, !b₀) (i₁, false)) +
            f (c (i₁, false) (i₁, true)), revOrient := [false] } : DPState β) =
          mapDPState f initF := by
      simp [initF, mapDPState, hf_add]
    have hinitT :
        ({ cost := f (c (i₀, b₀) (i₀, !b₀)) + f (c (i₀, !b₀) (i₁, true)) +
            f (c (i₁, true) (i₁, false)), revOrient := [true] } : DPState β) =
          mapDPState f initT := by
      simp [initT, mapDPState, hf_add]
    rw [hinitF, hinitT, dpWitFold_map f hf_add hf_le c i₁ (initF, initT) tail]
    set res := dpWitFold c i₁ (initF, initT) tail
    have hclose :
        pickBest
          { cost := (mapDPState f res.2.1).cost + f (c (res.1, true) (i₀, b₀)),
            revOrient := (mapDPState f res.2.1).revOrient }
          { cost := (mapDPState f res.2.2).cost + f (c (res.1, false) (i₀, b₀)),
            revOrient := (mapDPState f res.2.2).revOrient } =
        mapDPState f (pickBest
          { cost := res.2.1.cost + c (res.1, true) (i₀, b₀), revOrient := res.2.1.revOrient }
          { cost := res.2.2.cost + c (res.1, false) (i₀, b₀), revOrient := res.2.2.revOrient }) := by
      rw [← pickBest_map f hf_le]
      simp [mapDPState, hf_add]
    rw [hclose]
    rfl

/-- An additive map that keeps order commutes with `dpSolve` on cost and witness. -/
theorem dpSolve_map (f : α → β)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_le : ∀ x y, f x ≤ f y ↔ x ≤ y)
    (c : (I × Bool) → (I × Bool) → α) (i₀ : I) (rest : List I) :
    dpSolve (fun x y => f (c x y)) i₀ rest =
      mapSolveResult f (dpSolve c i₀ rest) := by
  unfold dpSolve
  rw [dpSolveFixedStart_map f hf_add hf_le c i₀ rest false,
      dpSolveFixedStart_map f hf_add hf_le c i₀ rest true]
  unfold mapSolveResult
  by_cases h : (dpSolveFixedStart c i₀ rest false).cost ≤
      (dpSolveFixedStart c i₀ rest true).cost
  · simp [h, (hf_le _ _).mpr h]
  · have h' : ¬ f (dpSolveFixedStart c i₀ rest false).cost ≤
        f (dpSolveFixedStart c i₀ rest true).cost :=
      fun hf => h ((hf_le _ _).mp hf)
    simp [h, h']

end CostHomomorphism

/-- The cast from rational edge costs to real edge costs keeps the solver output. -/
theorem dpSolve_ratCast (cQ : (I × Bool) → (I × Bool) → ℚ) (i₀ : I) (rest : List I) :
    let rQ := dpSolve cQ i₀ rest
    dpSolve (fun u v => (cQ u v : ℝ)) i₀ rest =
      { cost := (rQ.cost : ℝ)
        startOrient := rQ.startOrient
        restOrient := rQ.restOrient } :=
  dpSolve_map (Rat.cast : ℚ → ℝ) (fun x y => Rat.cast_add x y)
    (fun _ _ => Rat.cast_le) cQ i₀ rest

end MinPlusRecurrence

section RealTourTheorems

variable {I : Type*}

/-- Exact equality between `TSPRealTours.pathCost` and the algebraic open-chain cost. -/
theorem pathCost_orientedVerticesOfPairs (c : (I × Bool) → (I × Bool) → ℝ)
    (u : I) (b_u : Bool) (ps : List (I × Bool)) (z : I × Bool) :
    pathCost c (u, !b_u) (orientedVerticesOfPairs ps) z =
      tailCostPairs c u b_u ps +
        c ((lastPair u b_u ps).1, !(lastPair u b_u ps).2) z := by
  induction ps generalizing u b_u with
  | nil =>
    simp [pathCost, tailCostPairs, lastPair]
  | cons p ps ih =>
    rcases p with ⟨v, b_v⟩
    simp only [orientedVerticesOfPairs_cons, pathCost, tailCostPairs, lastPair, ih v b_v]
    ring

/-- Exact equality between closed `TSPRealTours.pathCost` and `cycleCostPairs`. -/
theorem pathCost_pairCycle (c : (I × Bool) → (I × Bool) → ℝ)
    (i₀ : I) (b₀ : Bool) (ps : List (I × Bool)) :
    pathCost c (i₀, b₀) ((i₀, !b₀) :: orientedVerticesOfPairs ps) (i₀, b₀) =
      cycleCostPairs c i₀ b₀ ps := by
  simp only [pathCost, pathCost_orientedVerticesOfPairs, cycleCostPairs]
  ring

theorem orientedTourCost_eq_cycleCostPairs (c : (I × Bool) → (I × Bool) → ℝ)
    (i₀ : I) (rest : List I) (σ : I → Bool) :
    orientedTourCost c i₀ rest σ =
      cycleCostPairs c i₀ (σ i₀) (rest.zip (rest.map σ)) := by
  have hzip : rest.zip (rest.map σ) = rest.map (fun i => (i, σ i)) := by
    induction rest with
    | nil => rfl
    | cons j js ih => simp [ih]
  rw [hzip]
  exact pathCost_pairCycle c i₀ (σ i₀) (rest.map fun i => (i, σ i))

/-- The witness tour has `pathCost` equal to `dpMinCost`. -/
theorem dpSolve_witness_pathCost (c : (I × Bool) → (I × Bool) → ℝ)
    (i₀ : I) (rest : List I) :
    let r := dpSolve c i₀ rest
    pathCost c (r.anchor i₀) (r.tail i₀ rest) (r.anchor i₀) = dpMinCost c i₀ rest := by
  dsimp only
  set r := dpSolve c i₀ rest
  have hval := dpSolve_valid c i₀ rest
  rw [SolveResult.anchor, SolveResult.tail, pathCost_pairCycle, ← hval.2]
  exact dpSolve_cost c i₀ rest

/-- Each orientation vector gives a closed tour cost of `dpMinCost` or more. -/
theorem dpMinCost_le_orientedTourCost (c : (I × Bool) → (I × Bool) → ℝ)
    (i₀ : I) (rest : List I) (σ : I → Bool) :
    dpMinCost c i₀ rest ≤ orientedTourCost c i₀ rest σ := by
  rw [orientedTourCost_eq_cycleCostPairs]
  exact dpMinCost_le_cycleCostPairs c i₀ rest (σ i₀) (rest.map σ) (by simp)

/-- On a duplicate-free column order, some orientation vector reaches `dpMinCost`. -/
theorem exists_orient_eq_dpMinCost (c : (I × Bool) → (I × Bool) → ℝ)
    (i₀ : I) (rest : List I) (hnd : (i₀ :: rest).Nodup) :
    ∃ σ : I → Bool, orientedTourCost c i₀ rest σ = dpMinCost c i₀ rest := by
  classical
  set r := dpSolve c i₀ rest
  have hval := dpSolve_valid c i₀ rest
  dsimp only at hval
  set ps := (i₀ :: rest).zip r.orientList
  have hfst : ps.map Prod.fst = i₀ :: rest := by
    apply List.map_fst_zip
    simp [SolveResult.orientList, r, hval.1]
  have hps_nd : (ps.map Prod.fst).Nodup := by
    rw [hfst]
    exact hnd
  let σ := orientOfPairs ps
  have hmap := map_orientOfPairs hps_nd
  rw [hfst] at hmap
  have hzip_eq : (i₀ :: rest).map (fun i => (i, σ i)) = (i₀, r.startOrient) :: rest.zip r.restOrient := by
    simpa [ps, SolveResult.orientList, List.zip_cons_cons] using hmap
  have hhead : σ i₀ = r.startOrient := by
    have h0 := congrArg List.head? hzip_eq
    simpa using h0
  have htail : rest.map (fun i => (i, σ i)) = rest.zip r.restOrient := by
    have ht := congrArg List.tail hzip_eq
    simpa using ht
  refine ⟨σ, ?_⟩
  unfold orientedTourCost orientedAnchor orientedTail orientedVertices
  rw [hhead, htail, pathCost_pairCycle, ← hval.2]
  exact dpSolve_cost c i₀ rest

/-- The witness tour output by `dpSolve` is a valid Hamiltonian tour. -/
theorem dpSolve_witness_isTour (c : (I × Bool) → (I × Bool) → ℝ)
    (i₀ : I) (rest : List I) (hord : IsColumnOrder (i₀ :: rest)) :
    let r := dpSolve c i₀ rest
    IsTour (r.anchor i₀) (r.tail i₀ rest) := by
  dsimp only
  set r := dpSolve c i₀ rest
  have hval := dpSolve_valid c i₀ rest
  dsimp only at hval
  have hfst : (rest.zip r.restOrient).map Prod.fst = rest := by
    apply List.map_fst_zip
    have hlen : r.restOrient.length = rest.length := hval.1
    omega
  have hord' : IsColumnOrder (i₀ :: (rest.zip r.restOrient).map Prod.fst) := by
    simpa [hfst] using hord
  exact isTour_of_pairs i₀ r.startOrient (rest.zip r.restOrient) hord'

/-- The witness tour output by `dpSolve` is compatible with the supplied column order. -/
theorem dpSolve_witness_isCompatible (c : (I × Bool) → (I × Bool) → ℝ)
    (i₀ : I) (rest : List I) (hord : IsColumnOrder (i₀ :: rest)) :
    let r := dpSolve c i₀ rest
    IsCompatibleTour (i₀ :: rest) (r.anchor i₀) (r.tail i₀ rest) := by
  classical
  dsimp only
  set r := dpSolve c i₀ rest
  have hval := dpSolve_valid c i₀ rest
  dsimp only at hval
  set ps := (i₀ :: rest).zip r.orientList
  have hfst : ps.map Prod.fst = i₀ :: rest := by
    apply List.map_fst_zip
    simp [SolveResult.orientList, r, hval.1]
  have hps_nd : (ps.map Prod.fst).Nodup := by
    rw [hfst]
    exact hord.2.1
  let σ := orientOfPairs ps
  have hmap := map_orientOfPairs hps_nd
  rw [hfst] at hmap
  have hzip_eq : (i₀ :: rest).map (fun i => (i, σ i)) =
      (i₀, r.startOrient) :: rest.zip r.restOrient := by
    simpa [ps, SolveResult.orientList, List.zip_cons_cons] using hmap
  have hverts : r.anchor i₀ :: r.tail i₀ rest = orientedVertices (i₀ :: rest) σ := by
    unfold orientedVertices
    rw [hzip_eq]
    rfl
  refine ⟨dpSolve_witness_isTour c i₀ rest hord, σ, Or.inl ?_⟩
  rw [hverts]
  exact IsCyclicRotation.refl _

/-- For symmetric costs, `dpSolve` gives a compatible tour of minimum cost. Its cost is `dpMinCost`. -/
theorem dpSolve_optimal_compatible (c : (I × Bool) → (I × Bool) → ℝ)
    (hs : ∀ u v, c u v = c v u) (i₀ : I) (rest : List I)
    (hord : IsColumnOrder (i₀ :: rest)) :
    let r := dpSolve c i₀ rest
    IsTour (r.anchor i₀) (r.tail i₀ rest) ∧
    IsCompatibleTour (i₀ :: rest) (r.anchor i₀) (r.tail i₀ rest) ∧
    pathCost c (r.anchor i₀) (r.tail i₀ rest) (r.anchor i₀) = dpMinCost c i₀ rest ∧
    ∀ a xs, IsCompatibleTour (i₀ :: rest) a xs →
      pathCost c (r.anchor i₀) (r.tail i₀ rest) (r.anchor i₀) ≤ pathCost c a xs a := by
  dsimp only
  refine ⟨dpSolve_witness_isTour c i₀ rest hord,
    dpSolve_witness_isCompatible c i₀ rest hord,
    dpSolve_witness_pathCost c i₀ rest, ?_⟩
  intro a xs hcomp
  rw [dpSolve_witness_pathCost c i₀ rest]
  rcases exists_orient_eq_pathCost_of_compatible c hs i₀ rest hcomp with ⟨σ, heq⟩
  rw [heq]
  exact dpMinCost_le_orientedTourCost c i₀ rest σ

/-- If one optimal tour respects the cyclic pair order, `dpSolve` gives a global optimum. -/
theorem dpSolve_global_optimal (c : (I × Bool) → (I × Bool) → ℝ)
    (hs : ∀ u v, c u v = c v u) (i₀ : I) (rest : List I)
    (hord : IsColumnOrder (i₀ :: rest))
    (hopt : ∃ aOpt xsOpt,
      IsCompatibleTour (i₀ :: rest) aOpt xsOpt ∧
      ∀ a xs, IsTour a xs → pathCost c aOpt xsOpt aOpt ≤ pathCost c a xs a) :
    let r := dpSolve c i₀ rest
    IsTour (r.anchor i₀) (r.tail i₀ rest) ∧
    IsCompatibleTour (i₀ :: rest) (r.anchor i₀) (r.tail i₀ rest) ∧
    pathCost c (r.anchor i₀) (r.tail i₀ rest) (r.anchor i₀) = dpMinCost c i₀ rest ∧
    ∀ a xs, IsTour a xs →
      pathCost c (r.anchor i₀) (r.tail i₀ rest) (r.anchor i₀) ≤ pathCost c a xs a := by
  dsimp only
  have hmain := dpSolve_optimal_compatible c hs i₀ rest hord
  rcases hopt with ⟨aOpt, xsOpt, hcomp, hglobal⟩
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, fun a xs ht => ?_⟩
  exact le_trans (hmain.2.2.2 aOpt xsOpt hcomp) (hglobal a xs ht)

private theorem dpMinCostList_le_of_cyclicRotation (c : (I × Bool) → (I × Bool) → ℝ)
    {cols₁ cols₂ : List I} (h₁ : cols₁ ≠ []) (h₂ : cols₂ ≠ [])
    (hrot : IsCyclicRotation cols₁ cols₂) :
    dpMinCostList c cols₂ h₂ ≤ dpMinCostList c cols₁ h₁ := by
  cases cols₁ with
  | nil => exact False.elim (h₁ rfl)
  | cons i₁ r₁ =>
    cases cols₂ with
    | nil => exact False.elim (h₂ rfl)
    | cons i₂ r₂ =>
      simp only [dpMinCostList]
      set res := dpSolve c i₁ r₁
      have hval := dpSolve_valid c i₁ r₁
      dsimp only at hval
      rcases hrot with ⟨p, q, hpq, hqp⟩
      set bs₁ := res.orientList
      have hlen₁ : bs₁.length = (i₁ :: r₁).length := by
        simp [bs₁, SolveResult.orientList, res, hval.1]
      have hlen_pq : p.length + q.length = bs₁.length := by
        rw [hlen₁, hpq, List.length_append]
      set bp := bs₁.take p.length
      set bq := bs₁.drop p.length
      have hbp_len : bp.length = p.length := by
        simp [bp]
        omega
      have hbq_len : bq.length = q.length := by
        simp [bq]
        omega
      have hbs₁_eq : bs₁ = bp ++ bq := (List.take_append_drop p.length bs₁).symm
      set bs₂ := bq ++ bp
      have hlen₂ : bs₂.length = (i₂ :: r₂).length := by
        rw [hqp, List.length_append, List.length_append, hbq_len, hbp_len]
      cases hbs₂ : bs₂ with
      | nil =>
        have hlen0 := congrArg List.length hbs₂
        rw [hlen₂] at hlen0
        simp at hlen0
      | cons b₂ br₂ =>
        have hbr₂_len : br₂.length = r₂.length := by
          have hl := congrArg List.length hbs₂
          rw [hlen₂] at hl
          simpa using hl.symm
        have hzip₁ : (i₁ :: r₁).zip bs₁ = p.zip bp ++ q.zip bq := by
          rw [hpq, hbs₁_eq, List.zip_append hbp_len.symm]
        have hzip₂ : (i₂ :: r₂).zip bs₂ = q.zip bq ++ p.zip bp := by
          rw [hqp, List.zip_append hbq_len.symm]
        have hrotV :
            IsCyclicRotation
              ((i₂, b₂) :: (i₂, !b₂) :: orientedVerticesOfPairs (r₂.zip br₂))
              ((i₁, res.startOrient) :: (i₁, !res.startOrient) ::
                orientedVerticesOfPairs (r₁.zip res.restOrient)) := by
          have hL :
              (i₂, b₂) :: (i₂, !b₂) :: orientedVerticesOfPairs (r₂.zip br₂) =
                orientedVerticesOfPairs (q.zip bq) ++ orientedVerticesOfPairs (p.zip bp) := by
            rw [← orientedVerticesOfPairs_append, ← hzip₂, hbs₂, List.zip_cons_cons]
            rfl
          have hR :
              (i₁, res.startOrient) :: (i₁, !res.startOrient) ::
                orientedVerticesOfPairs (r₁.zip res.restOrient) =
                orientedVerticesOfPairs (p.zip bp) ++ orientedVerticesOfPairs (q.zip bq) := by
            rw [← orientedVerticesOfPairs_append, ← hzip₁]
            simp [bs₁, SolveResult.orientList, List.zip_cons_cons]
          exact ⟨orientedVerticesOfPairs (q.zip bq), orientedVerticesOfPairs (p.zip bp), hL, hR⟩
        have hcost_eq :
            cycleCostPairs c i₂ b₂ (r₂.zip br₂) =
              cycleCostPairs c i₁ res.startOrient (r₁.zip res.restOrient) := by
          rw [← pathCost_pairCycle, ← pathCost_pairCycle]
          exact pathCost_of_cyclicRotation c hrotV
        calc
          dpMinCost c i₂ r₂
            ≤ cycleCostPairs c i₂ b₂ (r₂.zip br₂) :=
              dpMinCost_le_cycleCostPairs c i₂ r₂ b₂ br₂ hbr₂_len
          _ = cycleCostPairs c i₁ res.startOrient (r₁.zip res.restOrient) := hcost_eq
          _ = res.cost := hval.2.symm
          _ = dpMinCost c i₁ r₁ := dpSolve_cost c i₁ r₁

/-- Cyclic rotation of the column order keeps `dpMinCostList` constant for all costs. -/
theorem dpMinCostList_cyclicRotation (c : (I × Bool) → (I × Bool) → ℝ)
    {cols₁ cols₂ : List I} (h₁ : cols₁ ≠ []) (h₂ : cols₂ ≠ [])
    (hrot : IsCyclicRotation cols₁ cols₂) :
    dpMinCostList c cols₁ h₁ = dpMinCostList c cols₂ h₂ :=
  le_antisymm
    (dpMinCostList_le_of_cyclicRotation c h₂ h₁ hrot.symm)
    (dpMinCostList_le_of_cyclicRotation c h₁ h₂ hrot)

/-- `List.rotate` on the column order keeps `dpMinCostList` equal. -/
theorem dpMinCostList_rotate (c : (I × Bool) → (I × Bool) → ℝ)
    (cols : List I) (hne : cols ≠ []) (k : ℕ) :
    dpMinCostList c (cols.rotate k) (by simpa using hne) = dpMinCostList c cols hne :=
  dpMinCostList_cyclicRotation c (by simpa using hne) hne (isCyclicRotation_rotate cols k)

private theorem zip_map_not (xs : List I) (ys : List Bool) :
    xs.zip (ys.map (!·)) = (xs.zip ys).map (fun p => (p.1, !p.2)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih ys]

private theorem zip_reverse_eq {α β : Type*} (xs : List α) (ys : List β)
    (hlen : xs.length = ys.length) :
    xs.reverse.zip ys.reverse = (xs.zip ys).reverse := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hlen' : xs.reverse.length = ys.reverse.length := by simpa using hlen
      rw [List.reverse_cons, List.reverse_cons, List.zip_append hlen', ih ys hlen]
      simp

private theorem dpMinCostList_le_of_reverse (c : (I × Bool) → (I × Bool) → ℝ)
    (hs : ∀ u v, c u v = c v u) {cols₁ cols₂ : List I}
    (h₁ : cols₁ ≠ []) (h₂ : cols₂ ≠ []) (hrev : cols₂ = cols₁.reverse) :
    dpMinCostList c cols₂ h₂ ≤ dpMinCostList c cols₁ h₁ := by
  cases cols₁ with
  | nil => exact False.elim (h₁ rfl)
  | cons i₁ r₁ =>
    cases cols₂ with
    | nil => exact False.elim (h₂ rfl)
    | cons i₂ r₂ =>
      simp only [dpMinCostList]
      set res := dpSolve c i₁ r₁
      have hval := dpSolve_valid c i₁ r₁
      dsimp only at hval
      set bs₁ := res.orientList
      have hlen₁ : bs₁.length = (i₁ :: r₁).length := by
        simp [bs₁, SolveResult.orientList, res, hval.1]
      set bs₂ := bs₁.reverse.map (!·)
      have hlen₂ : bs₂.length = (i₂ :: r₂).length := by
        rw [hrev]
        simp [bs₂, hlen₁]
      cases hbs₂ : bs₂ with
      | nil =>
        have hl := congrArg List.length hbs₂
        rw [hlen₂] at hl
        simp at hl
      | cons b₂ br₂ =>
        have hbr₂_len : br₂.length = r₂.length := by
          have hl := congrArg List.length hbs₂
          rw [hlen₂] at hl
          simpa using hl.symm
        have hzip_rev :
            (i₂ :: r₂).zip (b₂ :: br₂) =
              ((i₁ :: r₁).zip bs₁).reverse.map (fun p => (p.1, !p.2)) := by
          rw [hrev, ← hbs₂]
          change (i₁ :: r₁).reverse.zip (bs₁.reverse.map (!·)) = _
          rw [zip_map_not, zip_reverse_eq _ _ hlen₁.symm]
        have hrevV :
            (i₂, b₂) :: (i₂, !b₂) :: orientedVerticesOfPairs (r₂.zip br₂) =
              ((i₁, res.startOrient) :: (i₁, !res.startOrient) ::
                orientedVerticesOfPairs (r₁.zip res.restOrient)).reverse := by
          change orientedVerticesOfPairs ((i₂ :: r₂).zip (b₂ :: br₂)) =
            (orientedVerticesOfPairs ((i₁ :: r₁).zip bs₁)).reverse
          rw [hzip_rev, orientedVerticesOfPairs_reverse]
        have hcost_eq :
            cycleCostPairs c i₂ b₂ (r₂.zip br₂) =
              cycleCostPairs c i₁ res.startOrient (r₁.zip res.restOrient) := by
          rw [← pathCost_pairCycle, ← pathCost_pairCycle]
          exact pathCost_of_reverse_list c hs hrevV
        calc
          dpMinCost c i₂ r₂
            ≤ cycleCostPairs c i₂ b₂ (r₂.zip br₂) :=
              dpMinCost_le_cycleCostPairs c i₂ r₂ b₂ br₂ hbr₂_len
          _ = cycleCostPairs c i₁ res.startOrient (r₁.zip res.restOrient) := hcost_eq
          _ = res.cost := hval.2.symm
          _ = dpMinCost c i₁ r₁ := dpSolve_cost c i₁ r₁

/-- Column-order reversal keeps `dpMinCostList` equal for symmetric real costs. -/
theorem dpMinCostList_reverse (c : (I × Bool) → (I × Bool) → ℝ)
    (hs : ∀ u v, c u v = c v u) (cols : List I) (hne : cols ≠ []) :
    dpMinCostList c cols.reverse (by simpa using hne) = dpMinCostList c cols hne := by
  apply le_antisymm
  · exact dpMinCostList_le_of_reverse c hs hne (by simpa using hne) rfl
  · exact dpMinCostList_le_of_reverse c hs (by simpa using hne) hne (List.reverse_reverse cols).symm

end RealTourTheorems

section RationalExample

/-- Upper-triangular rational edge table for a 4-column pair cycle. -/
def exRawQ (u v : Fin 4 × Bool) : ℚ :=
  match u.1.val, u.2, v.1.val, v.2 with
  | 0, false, 0, true  => 1 / 2
  | 1, false, 1, true  => 3 / 4
  | 2, false, 2, true  => 1 / 2
  | 3, false, 3, true  => 5 / 4
  | 0, true,  1, false => 1 / 2
  | 0, true,  1, true  => 3 / 2
  | 0, false, 1, false => 5 / 2
  | 0, false, 1, true  => 1 / 4
  | 1, true,  2, false => 1 / 4
  | 1, true,  2, true  => 7 / 4
  | 1, false, 2, false => 3 / 4
  | 1, false, 2, true  => 2
  | 2, true,  3, false => 2
  | 2, true,  3, true  => 1 / 4
  | 2, false, 3, false => 5 / 4
  | 2, false, 3, true  => 3 / 2
  | 0, false, 3, false => 7 / 2
  | 0, true,  3, false => 1 / 4
  | 0, false, 3, true  => 1 / 2
  | 0, true,  3, true  => 3
  | 0, _,     2, _     => 10
  | 1, _,     3, _     => 10
  | _, _,     _, _     => 0

/-- Symmetric matrix of exact rational edge costs on `Fin 4 × Bool`. -/
def exCostQ (u v : Fin 4 × Bool) : ℚ :=
  exRawQ u v + exRawQ v u

/-- Real cast of `exCostQ`. -/
def exCostR (u v : Fin 4 × Bool) : ℝ :=
  (exCostQ u v : ℝ)

theorem exCostQ_symm (u v : Fin 4 × Bool) : exCostQ u v = exCostQ v u :=
  add_comm _ _

theorem exCostR_symm (u v : Fin 4 × Bool) : exCostR u v = exCostR v u := by
  simp only [exCostR, exCostQ_symm]

/-- Supplied Q-node order on `Fin 4`. -/
def exCols : List (Fin 4) := [0, 1, 2, 3]

theorem exCols_isColumnOrder : IsColumnOrder exCols := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  fin_cases i <;> decide

/-- Exact rational DP evaluation for `[0, 1, 2, 3]`.
The fixed-start branch `false` has minimum `25 / 4` and branch `true` has minimum `9 / 2`. -/
theorem ex_dpSolve_eval :
    dpSolve exCostQ 0 [1, 2, 3] =
      { cost := 9 / 2, startOrient := true, restOrient := [true, false, true] } := by
  decide +kernel

theorem ex_dpFixedStart_eval :
    dpFixedStart exCostQ 0 [1, 2, 3] false = 25 / 4 ∧
    dpFixedStart exCostQ 0 [1, 2, 3] true = 9 / 2 := by
  decide +kernel

/-- Direct rational verification that rotation and reversal give the same exact minimum `9 / 2`. -/
theorem ex_rotate_reverse_eval :
    dpMinCost exCostQ 2 [3, 0, 1] = 9 / 2 ∧
    dpMinCost exCostQ 3 [2, 1, 0] = 9 / 2 := by
  decide +kernel

/-- For the four columns, the witness is a compatible tour. Its cost of `9 / 2` is the minimum for this order. -/
theorem ex_real_optimal_compatible :
    let a : Fin 4 × Bool := (0, true)
    let xs : List (Fin 4 × Bool) :=
      [(0, false), (1, true), (1, false), (2, false), (2, true), (3, true), (3, false)]
    IsTour a xs ∧
    IsCompatibleTour exCols a xs ∧
    pathCost exCostR a xs a = (9 / 2 : ℝ) ∧
    ∀ a' xs', IsCompatibleTour exCols a' xs' → (9 / 2 : ℝ) ≤ pathCost exCostR a' xs' a' := by
  have hmain := dpSolve_optimal_compatible exCostR exCostR_symm 0 [1, 2, 3] exCols_isColumnOrder
  have hcast : dpSolve exCostR 0 [1, 2, 3] =
      { cost := (9 / 2 : ℝ), startOrient := true, restOrient := [true, false, true] } := by
    have hc := dpSolve_ratCast exCostQ 0 [1, 2, 3]
    rw [ex_dpSolve_eval] at hc
    simpa [exCostR] using hc
  have hmin : dpMinCost exCostR 0 [1, 2, 3] = (9 / 2 : ℝ) := by
    rw [← dpSolve_cost exCostR 0 [1, 2, 3], hcast]
  rcases hmain with ⟨htour, hcomp, hcost, hopt⟩
  rw [hcast] at htour hcomp hcost hopt
  rw [hmin] at hcost
  refine ⟨htour, hcomp, hcost, fun a' xs' hc' => ?_⟩
  have hle := hopt a' xs' hc'
  linarith

end RationalExample

#print axioms dpSolve_witness_pathCost
#print axioms dpMinCost_le_orientedTourCost
#print axioms exists_orient_eq_dpMinCost
#print axioms dpSolve_optimal_compatible
#print axioms dpSolve_global_optimal
#print axioms dpMinCostList_cyclicRotation
#print axioms dpMinCostList_rotate
#print axioms dpMinCostList_reverse
#print axioms ex_dpSolve_eval
#print axioms ex_real_optimal_compatible

end PairCycle
