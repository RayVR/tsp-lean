import DirectedProjection

/-!
# Clone Tour Expansion

The expansion puts each complete fiber in the sequence of a base tour.
-/

namespace DirectedExpansion

open Finset TSPRealTours

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Select one clone from each fiber. -/
def fiberRep (p : W → V) (hp : Function.Surjective p) (v : V) : W :=
  Classical.choose (hp v)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem fiberRep_spec (p : W → V) (hp : Function.Surjective p) (v : V) :
    p (fiberRep p hp v) = v :=
  Classical.choose_spec (hp v)

/-- Put a selected clone first. Then put the other clones from its fiber. -/
def fiberOrder (p : W → V) (hp : Function.Surjective p) (v : V) : List W :=
  fiberRep p hp v :: ((univ.filter fun w ↦ p w = v).erase (fiberRep p hp v)).toList

/-- Expand each base vertex to its complete fiber. -/
def cloneOrder (p : W → V) (hp : Function.Surjective p) (a : V) (l : List V) : List W :=
  (a :: l).flatMap (fiberOrder p hp)

/-- The selected clone above the base root is the clone-tour root. -/
def cloneRoot (p : W → V) (hp : Function.Surjective p) (a : V) : W :=
  fiberRep p hp a

/-- Remove the clone-tour root from the complete clone sequence. -/
def cloneTail (p : W → V) (hp : Function.Surjective p) (a : V) (l : List V) : List W :=
  (cloneOrder p hp a l).tail

omit [Fintype V] in
private theorem mem_fiberOrder_iff (p : W → V) (hp : Function.Surjective p)
    (v : V) (w : W) :
    w ∈ fiberOrder p hp v ↔ p w = v := by
  constructor
  · intro hw
    simp only [fiberOrder, List.mem_cons, Finset.mem_toList, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with rfl | hw
    · exact fiberRep_spec p hp v
    · exact hw.2
  · intro hw
    by_cases heq : w = fiberRep p hp v
    · exact List.mem_cons.mpr (Or.inl heq)
    · apply List.mem_cons.mpr
      exact Or.inr (Finset.mem_toList.mpr (Finset.mem_erase.mpr
        ⟨heq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩))

omit [Fintype V] in
private theorem nodup_fiberOrder (p : W → V) (hp : Function.Surjective p) (v : V) :
    (fiberOrder p hp v).Nodup := by
  unfold fiberOrder
  rw [List.nodup_cons]
  exact ⟨by simp, Finset.nodup_toList _⟩

omit [Fintype V] in
private theorem cloneOrder_nodup (p : W → V) (hp : Function.Surjective p)
    {a : V} {l : List V} (htour : IsTour a l) :
    (cloneOrder p hp a l).Nodup := by
  have hbase : (a :: l).Nodup := List.nodup_cons.mpr ⟨htour.2.1, htour.1⟩
  rw [cloneOrder, List.nodup_flatMap]
  constructor
  · intro v _
    exact nodup_fiberOrder p hp v
  · apply hbase.imp
    intro v w hvw
    unfold Function.onFun
    rw [List.disjoint_left]
    intro q hq hqw
    rw [mem_fiberOrder_iff] at hq hqw
    exact hvw (hq.symm.trans hqw)

omit [Fintype V] in
private theorem mem_cloneOrder (p : W → V) (hp : Function.Surjective p)
    {a : V} {l : List V} (htour : IsTour a l) (w : W) :
    w ∈ cloneOrder p hp a l := by
  rw [cloneOrder, List.mem_flatMap]
  refine ⟨p w, ?_, (mem_fiberOrder_iff p hp (p w) w).mpr rfl⟩
  exact List.mem_cons.mpr (htour.2.2 (p w))

omit [Fintype V] in
private theorem cloneOrder_cons (p : W → V) (hp : Function.Surjective p)
    (a : V) (l : List V) :
    cloneOrder p hp a l = cloneRoot p hp a :: cloneTail p hp a l := by
  unfold cloneTail cloneOrder cloneRoot fiberOrder
  simp

omit [Fintype V] in
/-- The expanded sequence is a tour of all clones. -/
theorem cloneTour_isTour (p : W → V) (hp : Function.Surjective p)
    {a : V} {l : List V} (htour : IsTour a l) :
    IsTour (cloneRoot p hp a) (cloneTail p hp a l) := by
  have hn := cloneOrder_nodup p hp htour
  rw [cloneOrder_cons] at hn
  obtain ⟨hroot, htail⟩ := List.nodup_cons.mp hn
  refine ⟨htail, hroot, fun w ↦ ?_⟩
  have hw := mem_cloneOrder p hp htour w
  rw [cloneOrder_cons] at hw
  exact List.mem_cons.mp hw

omit [Fintype V] in
private theorem map_fiberOrder (p : W → V) (hp : Function.Surjective p) (v : V) :
    (fiberOrder p hp v).map p = List.replicate (fiberOrder p hp v).length v := by
  have hrep : (fiberOrder p hp v).map p =
      List.replicate ((fiberOrder p hp v).map p).length v := by
    apply List.eq_replicate_length.mpr
    intro b hb
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    exact (mem_fiberOrder_iff p hp v w).mp hw
  simpa using hrep

omit [Fintype V] [DecidableEq V] in
private theorem pathCost_replicate_append (c : V → V → ℝ)
    (hdiag : ∀ v, c v v = 0) (v z : V) (n : ℕ) (l : List V) :
    pathCost c v (List.replicate n v ++ l) z = pathCost c v l z := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pathCost, hdiag, ih]

omit [Fintype V] [DecidableEq V] in
private theorem pathCost_flatMap_replicate (c : V → V → ℝ)
    (hdiag : ∀ v, c v v = 0) (k : V → ℕ) (hk : ∀ v, 0 < k v)
    (a z : V) (l : List V) :
    pathCost c a (l.flatMap fun v ↦ List.replicate (k v) v) z = pathCost c a l z := by
  induction l generalizing a with
  | nil => rfl
  | cons v l ih =>
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hk v))
      rw [List.flatMap_cons, hn, List.replicate_succ, List.cons_append, pathCost]
      rw [pathCost_replicate_append c hdiag, ih]
      rfl

omit [Fintype V] in
private theorem map_cloneOrder (p : W → V) (hp : Function.Surjective p)
    (a : V) (l : List V) :
    (cloneOrder p hp a l).map p =
      (a :: l).flatMap fun v ↦ List.replicate (fiberOrder p hp v).length v := by
  unfold cloneOrder
  generalize a :: l = vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.flatMap_cons, List.map_append]
      rw [map_fiberOrder, ih]

omit [Fintype V] in
/-- The projected cost of the clone tour is equal to the base-tour cost. -/
theorem projected_cost (p : W → V) (hp : Function.Surjective p)
    (c : V → V → ℝ) (hdiag : ∀ v, c v v = 0)
    (a : V) (l : List V) :
    pathCost (fun u v ↦ c (p u) (p v)) (cloneRoot p hp a)
        (cloneTail p hp a l) (cloneRoot p hp a) = pathCost c a l a := by
  have hk : ∀ v, 0 < (fiberOrder p hp v).length := by
    intro v
    simp [fiberOrder]
  have hflat := pathCost_flatMap_replicate c hdiag
    (fun v ↦ (fiberOrder p hp v).length) hk a a (a :: l)
  have hroot : p (cloneRoot p hp a) = a := fiberRep_spec p hp a
  have horder := cloneOrder_cons p hp a l
  have hmap := map_cloneOrder p hp a l
  rw [horder, List.map_cons, hroot] at hmap
  rw [← hmap] at hflat
  simp only [List.map_cons, pathCost, hdiag, zero_add] at hflat
  rw [← DirectedProjection.pathCost_map p c]
  simpa [hroot] using hflat

omit [Fintype V] in
/-- The explicit clone tour satisfies the specified cost formula. -/
theorem cloneTour_cost [Nontrivial W]
    (p : W → V) (hp : Function.Surjective p)
    (c : V → V → ℝ) (hdiag : ∀ v, c v v = 0) (M : ℝ)
    {a : V} {l : List V} (htour : IsTour a l) :
    pathCost (DirectedProjection.cost p c M) (cloneRoot p hp a)
        (cloneTail p hp a l) (cloneRoot p hp a) =
      M * pathCost c a l a + Fintype.card W := by
  rw [DirectedProjection.cost_formula p c M (cloneTour_isTour p hp htour)]
  rw [projected_cost p hp c hdiag]

#print axioms cloneTour_isTour
#print axioms projected_cost
#print axioms cloneTour_cost

end

end DirectedExpansion
