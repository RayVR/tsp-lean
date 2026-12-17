import ThetaGraph
import ThetaSharp
import StretchRails
import Mathlib.Data.List.ChainOfFn

namespace ThetaPath

open TSPRealTours

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Aug (V : Type*) (h : ℕ) := V ⊕ Fin (h + 1)

def augLane (lane : V → Fin 3) : Aug V h → Fin 3
  | Sum.inl v => lane v
  | Sum.inr _ => 2

def augPos (pos : V → ℕ) : Aug V h → ℕ
  | Sum.inl v => pos v
  | Sum.inr j => j.1

def added (h : ℕ) : List (Aug V h) :=
  (List.finRange (h + 1)).reverse.map Sum.inr

private lemma pathCost_one {W : Type*} (d : W → W → ℝ) (x z : W) (l : List W)
    (hchain : (x :: (l ++ [z])).Chain' fun u v => d u v = 1) :
    pathCost d x l z = l.length + 1 := by
  induction l generalizing x with
  | nil => simpa [pathCost] using hchain
  | cons y l ih =>
      rw [List.cons_append, List.chain'_cons] at hchain
      simp only [pathCost, hchain.1, ih y hchain.2]
      norm_num
      ring

private lemma pathCost_append {W : Type*} (d : W → W → ℝ) (x y z : W)
    (xs ys : List W) :
    pathCost d x (xs ++ y :: ys) z = pathCost d x xs y + pathCost d y ys z := by
  induction xs generalizing x with
  | nil => rfl
  | cons u us ih => simp [pathCost, ih, add_assoc]

def augCost (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) : Aug V h → Aug V h → ℝ :=
  StretchRails.graphDist h (augLane lane) (augPos pos)

omit [Fintype V] [DecidableEq V] in
private lemma added_head (h : ℕ) :
    (added (V := V) h).head? = some (Sum.inr (Fin.last h)) := by
  simp only [added, List.head?_map, List.head?_reverse]
  rw [List.getLast?_eq_getLast_of_ne_nil (by simp)]
  change some (Sum.inr ((List.finRange (h + 1)).getLast _)) = _
  simp only [Option.some.injEq, Sum.inr.injEq]
  exact List.getLast_ofFn_succ _

omit [Fintype V] [DecidableEq V] in
private lemma added_last (h : ℕ) :
    (added (V := V) h).getLast? = some (Sum.inr (0 : Fin (h + 1))) := by
  simp [added, List.getLast?_reverse, List.finRange]

omit [Fintype V] in
private lemma added_chain (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) :
    (added (V := V) h).Chain' (fun u v => augCost h lane pos u v = 1) := by
  rw [added, List.chain'_map, List.chain'_reverse]
  rw [List.finRange, List.chain'_ofFn]
  intro i hi
  simp [augCost, StretchRails.graphDist, augLane, augPos, ThetaMetric.dist,
    Nat.dist, abs_of_nonneg, abs_of_nonpos]
  simp only [Function.flip_def]
  split_ifs with heq
  · have hval := congrArg Fin.val heq
    simp at hval
  · norm_num

omit [Fintype V] in
private lemma closing_chain (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    {s t : V} (hs : pos s = 0) (ht : pos t = h) :
    (Sum.inl t :: (added (V := V) h ++ [Sum.inl s])).Chain'
      (fun u v => augCost h lane pos u v = 1) := by
  change ([Sum.inl t] ++ added (V := V) h ++ [Sum.inl s]).Chain' _
  rw [List.chain'_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.chain'_append]
    refine ⟨by simp, added_chain h lane pos, ?_⟩
    intro x hx y hy
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    rw [added_head] at hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst x
    subst y
    by_cases hlt : lane t = 2
    · simp [augCost, StretchRails.graphDist, augLane, augPos, ThetaMetric.dist, ht, hlt]
    · simp [augCost, StretchRails.graphDist, augLane, augPos, ThetaMetric.dist, ht, hlt]
      right
      linarith
  · simp
  · intro x hx y hy
    rw [List.getLast?_append] at hx
    rw [added_last] at hx
    simp only [List.getLast?_singleton, Option.some_or, Option.mem_def,
      Option.some.injEq] at hx
    simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
    subst x
    subst y
    by_cases hls : lane s = 2 <;>
      simp [augCost, StretchRails.graphDist, augLane, augPos, ThetaMetric.dist, hs, hls]

omit [Fintype V] in
private lemma closing_cost (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    {s t : V} (hs : pos s = 0) (ht : pos t = h) :
    pathCost (augCost h lane pos) (Sum.inl t) (added (V := V) h) (Sum.inl s) = h + 2 := by
  rw [pathCost_one _ _ _ _ (closing_chain h lane pos hs ht)]
  simp [added]
  ring

omit [Fintype V] in
private lemma pathCost_inl (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (c : V → V → ℝ)
    (hc : ∀ u v, c u v = if u = v then 0 else max 1 (ThetaMetric.dist h lane pos u v))
    (s t : V) (l : List V) :
    pathCost (augCost h lane pos) (Sum.inl s) (l.map Sum.inl) (Sum.inl t) =
      pathCost c s l t := by
  have hcost : ∀ u v, augCost h lane pos (Sum.inl u) (Sum.inl v) = c u v := by
    intro u v
    simp [augCost, StretchRails.graphDist, ThetaMetric.dist, augLane, augPos, hc]
  induction l generalizing s with
  | nil => simp [pathCost, hcost]
  | cons u us ih =>
      simp [pathCost, ih, hcost]

omit [Fintype V] [DecidableEq V] in
private lemma augmented_tour (h : ℕ) {s t : V} {l : List V}
    (hnodup : (s :: (l ++ [t])).Nodup)
    (hexhaust : ∀ v, v ∈ s :: (l ++ [t])) :
    IsTour (Sum.inl s)
      ((l ++ [t]).map Sum.inl ++ added (V := V) h) := by
  have htail : (l ++ [t]).Nodup := hnodup.tail
  have hadd : (added (V := V) h).Nodup := by
    exact List.Nodup.map (f := Sum.inr) Sum.inr_injective
      (List.nodup_reverse.mpr (List.nodup_finRange (h + 1)))
  refine ⟨List.nodup_append.mpr ⟨htail.map Sum.inl_injective, hadd, ?_⟩, ?_, ?_⟩
  · rw [List.disjoint_left]
    intro a ha
    rcases List.mem_map.mp ha with ⟨v, hv, rfl⟩
    simp [added]
  · rw [List.mem_append]
    push_neg
    constructor
    · intro hsMem
      rcases List.mem_map.mp hsMem with ⟨a, ha, has⟩
      have has' : a = s := Sum.inl_injective has
      subst a
      exact hnodup.not_mem ha
    · simp [added]
  · intro v
    rcases v with v | j
    · have hv := hexhaust v
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact Or.inl rfl
      · right
        exact List.mem_append_left _ (List.mem_map_of_mem hv)
    · right
      simp [added, List.mem_finRange]

omit [Fintype V] in
private lemma augmented_cost (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (c : V → V → ℝ)
    (hc : ∀ u v, c u v = if u = v then 0 else max 1 (ThetaMetric.dist h lane pos u v))
    {s t : V} (l : List V) (hs : pos s = 0) (ht : pos t = h) :
    pathCost (augCost h lane pos) (Sum.inl s)
        ((l ++ [t]).map Sum.inl ++ added (V := V) h) (Sum.inl s) =
      pathCost c s l t + (h + 2) := by
  simp only [List.map_append, List.map_singleton, List.append_assoc]
  change pathCost (augCost h lane pos) (Sum.inl s)
      (l.map Sum.inl ++ Sum.inl t :: added (V := V) h) (Sum.inl s) = _
  rw [pathCost_append]
  rw [pathCost_inl h lane pos c hc]
  rw [closing_cost h lane pos hs ht]

private lemma fin_boundary_card (h : ℕ) (hh : 3 ≤ h) :
    ({x : Fin (h + 1) | x.1 = 0 ∨ x.1 = h} : Finset _).card = 2 := by
  have heq : ({x : Fin (h + 1) | x.1 = 0 ∨ x.1 = h} : Finset _) =
      {0, Fin.last h} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (hx | hx)
      · left
        apply Fin.ext
        exact hx
      · right
        apply Fin.ext
        exact hx
    · rintro (hx | hx)
      · left
        subst x
        rfl
      · right
        subst x
        rfl
  rw [heq]
  apply Finset.card_pair
  intro heq0
  have := congrArg Fin.val heq0
  simp at this
  omega

omit [DecidableEq V] in
private lemma augmented_hubs_card (h : ℕ) (hh : 3 ≤ h) (pos : V → ℕ) :
    (ThetaSharp.hubs h (augPos (h := h) pos)).card =
      StretchRails.boundaryCount h pos + 2 := by
  simp only [ThetaSharp.hubs, StretchRails.boundaryCount, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_const_zero, Finset.sum_ite_irrel, Finset.mem_univ,
    if_true]
  rw [Fintype.sum_sum_type]
  simp only [augPos]
  congr 1
  rw [← Finset.sum_filter]
  rw [← Finset.card_eq_sum_ones]
  exact fin_boundary_card h hh

/-- A Hamiltonian path between opposite hubs pays one more rail length. -/
theorem path_lower (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h)
    (hcover : ∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h → ∃ v, lane v = i ∧ pos v = j)
    (hh : 3 ≤ h) (c : V → V → ℝ)
    (hc : ∀ u v, c u v = if u = v then 0 else max 1 (ThetaMetric.dist h lane pos u v))
    {s t : V} {l : List V} (hs : pos s = 0) (ht : pos t = h)
    (hnodup : (s :: (l ++ [t])).Nodup)
    (hexhaust : ∀ v, v ∈ s :: (l ++ [t])) :
    ((StretchRails.boundaryCount h pos + 2 * (h - 1) + h - 4 : ℕ) : ℝ) ≤
      pathCost c s l t := by
  have hpos' : ∀ u : Aug V h, augPos pos u ≤ h := by
    intro u
    rcases u with u | j
    · exact hpos u
    · exact Nat.le_of_lt_succ j.2
  have hcover' : ∀ i : Fin 3, ∀ j ≤ h,
      ∃ u : Aug V h, augLane lane u = i ∧ augPos pos u = j := by
    intro i j hj
    by_cases hi : i = 2
    · subst i
      exact ⟨Sum.inr ⟨j, Nat.lt_succ_iff.mpr hj⟩, rfl, rfl⟩
    · obtain ⟨v, hv, hp⟩ := hcover i hi j hj
      exact ⟨Sum.inl v, hv, hp⟩
  have hlower := ThetaSharp.tour_lower h (augLane lane) (augPos pos)
    hpos' hcover' hh (augCost h lane pos) (fun _ _ => rfl)
    (augmented_tour h hnodup hexhaust)
  rw [augmented_hubs_card h hh pos, augmented_cost h lane pos c hc l hs ht] at hlower
  have harith :
      (4 * h - 6) + (StretchRails.boundaryCount h pos + 2) =
        (StretchRails.boundaryCount h pos + 2 * (h - 1) + h - 4) + (h + 2) := by
    omega
  rw [← Nat.cast_add, harith] at hlower
  push_cast at hlower
  linarith

#print axioms path_lower

end ThetaPath
