import SelectedCutTours

namespace SharpDirty
open TSPRealTours SelectedCutTours

/-- Vertex set of the instance with `m` dirty vertices. -/
inductive V (m : ℕ) where
  | x (b : Bool)
  | d (i : Fin m)
  | y (j : Fin (m + 1))
  deriving DecidableEq

/-- Cut function that gives `false` for `S` and `true` for `T`. -/
def cutS {m : ℕ} : V m → Bool
  | .x _ => false
  | .d _ => false
  | .y _ => true

/-- Cut function that separates the two clean vertices in `X` from all other vertices. -/
def cutX {m : ℕ} : V m → Bool
  | .x _ => false
  | .d _ => true
  | .y _ => true

/-- Boolean test for the dirty set `D`. -/
def isDirty {m : ℕ} : V m → Bool
  | .d _ => true
  | _ => false

/-- Finite set of the `m` dirty vertices. -/
def dirtySet (m : ℕ) : Finset (V m) :=
  Finset.univ.map ⟨V.d, fun _ _ h => V.d.inj h⟩

/-- Symmetric edge cost of the instance. -/
def cost {m : ℕ} : V m → V m → ℝ
  | .x _, .y _ => 1
  | .y _, .x _ => 1
  | .x _, .d _ => 2
  | .d _, .x _ => 2
  | .d _, .d _ => 2
  | _, _ => 0

theorem mem_dirtySet {m : ℕ} {v : V m} :
    v ∈ dirtySet m ↔ ∃ i : Fin m, v = V.d i := by
  simp [dirtySet, eq_comm]

theorem mem_dirtySet_iff_isDirty {m : ℕ} {v : V m} :
    v ∈ dirtySet m ↔ isDirty v = true := by
  cases v <;> simp [dirtySet, isDirty]

/-- The dirty set has `m` elements. -/
theorem dirtySet_card (m : ℕ) : (dirtySet m).card = m := by
  simp [dirtySet]

/-- The edge cost is symmetric. -/
theorem cost_symm {m : ℕ} (u v : V m) : cost u v = cost v u := by
  cases u <;> cases v <;> rfl

/-- Clean vertices on opposite sides obey the strict exchange inequality for two edges. -/
theorem clean_exchange (m : ℕ) (a b x y : V m)
    (ha : cutS a = false) (hx : cutS x = false)
    (hb : cutS b = true) (hy : cutS y = true)
    (da : a ∉ dirtySet m) (db : b ∉ dirtySet m)
    (dx : x ∉ dirtySet m) (dy : y ∉ dirtySet m)
    (_hax : a ≠ x) (_hby : b ≠ y) :
    cost a x + cost b y < cost a b + cost x y := by
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp [cutS, dirtySet, cost] at ha hx hb hy da db dx dy ⊢

/-- List of `[y_i, d_i]` pairs for a list of dirty indices. -/
def altList {m : ℕ} (xs : List (Fin m)) : List (V m) :=
  xs.flatMap (fun i => [V.y i.castSucc, V.d i])

/-- Explicit tour tail after the anchor `V.x false`. -/
def optTour (m : ℕ) : List (V m) :=
  V.x true :: ((List.ofFn (fun i : Fin m => [V.y i.castSucc, V.d i])).flatten ++
    [V.y (Fin.last m)])

private theorem optTour_eq_altList (m : ℕ) :
    optTour m = V.x true :: (altList (List.finRange m) ++ [V.y (Fin.last m)]) := by
  simp [optTour, altList, List.ofFn_eq_map, List.flatMap_def]

private theorem mem_altList {m : ℕ} {xs : List (Fin m)} {v : V m} :
    v ∈ altList xs ↔ (∃ i ∈ xs, v = V.y i.castSucc) ∨ (∃ i ∈ xs, v = V.d i) := by
  simp only [altList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩

private theorem nodup_altList {m : ℕ} {xs : List (Fin m)} (h : xs.Nodup) :
    (altList xs).Nodup := by
  induction xs with
  | nil => simp [altList]
  | cons i xs ih =>
    obtain ⟨hi, hxs⟩ := List.nodup_cons.mp h
    simp only [altList, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
    refine ⟨?_, ?_, ih hxs⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨by simp, ?_⟩
      intro hm
      rw [← altList, mem_altList] at hm
      rcases hm with ⟨j, hj, heq⟩ | ⟨j, _, heq⟩
      · have hij : i = j := Fin.castSucc_inj.mp (V.y.inj heq)
        exact hi (hij ▸ hj)
      · cases heq
    · intro hm
      rw [← altList, mem_altList] at hm
      rcases hm with ⟨j, _, heq⟩ | ⟨j, hj, heq⟩
      · cases heq
      · have hij : i = j := V.d.inj heq
        exact hi (hij ▸ hj)

/-- The list `optTour m` gives a Hamiltonian tour with anchor `V.x false`. -/
theorem optTour_isTour (m : ℕ) : IsTour (V.x false) (optTour m) := by
  rw [optTour_eq_altList]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm
      simp only [List.mem_append, mem_altList, List.mem_singleton] at hm
      rcases hm with (⟨_, _, heq⟩ | ⟨_, _, heq⟩) | heq <;> cases heq
    · apply List.Nodup.append (nodup_altList (List.nodup_finRange m)) (List.nodup_singleton _)
      intro v hv hw
      rw [List.mem_singleton] at hw
      subst hw
      rw [mem_altList] at hv
      rcases hv with ⟨i, _, heq⟩ | ⟨_, _, heq⟩
      · exact Fin.castSucc_ne_last i (V.y.inj heq).symm
      · cases heq
  · intro hm
    simp [mem_altList] at hm
  · intro v
    cases v with
    | x b =>
      cases b
      · exact Or.inl rfl
      · exact Or.inr (by simp)
    | d i =>
      exact Or.inr (by
        simp only [List.mem_cons, List.mem_append, mem_altList]
        exact Or.inr (Or.inl (Or.inr ⟨i, List.mem_finRange i, rfl⟩)))
    | y j =>
      refine Fin.lastCases ?_ ?_ j
      · exact Or.inr (by simp)
      · intro i
        exact Or.inr (by
          simp only [List.mem_cons, List.mem_append, mem_altList]
          exact Or.inr (Or.inl (Or.inl ⟨i, List.mem_finRange i, rfl⟩)))

private theorem pathCost_altList_from_d {m : ℕ} (xs : List (Fin m)) (i : Fin m) (k : Fin (m + 1)) :
    pathCost cost (V.d i) (altList xs ++ [V.y k]) (V.x false) = 1 := by
  induction xs generalizing i with
  | nil =>
    simp [altList, pathCost, cost]
  | cons j xs ih =>
    simp only [altList, List.flatMap_cons, List.cons_append, List.nil_append, pathCost, cost]
    rw [← altList, ih j]
    ring

/-- The tour `optTour m` has cost `2`. -/
theorem optTour_cost (m : ℕ) :
    pathCost cost (V.x false) (optTour m) (V.x false) = 2 := by
  rw [optTour_eq_altList]
  cases h : List.finRange m with
  | nil =>
    simp [altList, pathCost, cost]
    norm_num
  | cons i xs =>
    simp only [altList, List.flatMap_cons, List.cons_append, List.nil_append, pathCost, cost]
    rw [← altList, pathCost_altList_from_d xs i (Fin.last m)]
    norm_num

private theorem crossing_altList_from_d {m : ℕ} (xs : List (Fin m)) (i : Fin m)
    (k : Fin (m + 1)) :
    crossing cutS (V.d i) (altList xs ++ [V.y k]) (V.x false) = 2 * xs.length + 2 := by
  induction xs generalizing i with
  | nil =>
    simp [altList, crossing, cutS]
  | cons j xs ih =>
    simp only [altList, List.flatMap_cons, List.cons_append, List.nil_append, crossing, cutS]
    rw [← altList, ih j]
    simp
    omega

/-- The tour `optTour m` crosses `(S, T)` `2 * m + 2` times. -/
theorem optTour_crossing (m : ℕ) :
    crossing cutS (V.x false) (optTour m) (V.x false) = 2 * m + 2 := by
  rw [optTour_eq_altList]
  have hlen : (List.finRange m).length = m := List.length_finRange
  cases h : List.finRange m with
  | nil =>
    rw [h] at hlen
    simp [altList, crossing, cutS, ← hlen]
  | cons i xs =>
    rw [h, List.length_cons] at hlen
    simp only [altList, List.flatMap_cons, List.cons_append, List.nil_append, crossing, cutS]
    rw [← altList, crossing_altList_from_d xs i (Fin.last m)]
    simp
    omega

private theorem up_pos_of_true {α : Type*} (s : α → Bool) (a : α) (l : List α) (z : α)
    (ha : s a = false) (h : ∃ b ∈ l, s b = true) : 1 ≤ up s a l z := by
  induction l generalizing a with
  | nil => simp at h
  | cons b l ih =>
    cases hb : s b
    · have h' : ∃ v ∈ l, s v = true := by
        obtain ⟨v, hv, hv'⟩ := h
        rcases List.mem_cons.mp hv with rfl | hv
        · simp [hb] at hv'
        · exact ⟨v, hv, hv'⟩
      simpa [up, ha, hb] using ih b hb h'
    · simp [up, ha, hb]

/-- Each tour crosses `cutX` a minimum of two times. -/
theorem two_le_crossing_cutX {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l) :
    2 ≤ crossing cutX r l r := by
  cases hr : cutX r
  · have hne : V.y (Fin.last m) ≠ r := by
      intro heq
      subst heq
      simp [cutX] at hr
    have hmem : V.y (Fin.last m) ∈ l := (ht.2.2 _).resolve_left hne
    have hup := up_pos_of_true cutX r l r hr ⟨V.y (Fin.last m), hmem, rfl⟩
    rw [SelectedCutTours.closed_crossing]
    omega
  · have hr' : cutXᶜ r = false := by simp [hr]
    have hne : V.x false ≠ r := by
      intro heq
      subst heq
      simp [cutX] at hr
    have hmem : V.x false ∈ l := (ht.2.2 _).resolve_left hne
    have hup := up_pos_of_true cutXᶜ r l r hr' ⟨V.x false, hmem, by simp [cutX]⟩
    rw [← SelectedCutTours.crossing_compl, SelectedCutTours.closed_crossing]
    omega

private theorem pathCost_cut_eq_crossing {α : Type*} (s : α → Bool) (a : α) (l : List α) (z : α) :
    pathCost (fun u v => if s u != s v then (1 : ℝ) else 0) a l z = (crossing s a l z : ℝ) := by
  induction l generalizing a with
  | nil =>
    cases hs : s a != s z <;> simp [pathCost, crossing, hs]
  | cons b l ih =>
    rw [pathCost, crossing, ih b]
    cases hs : s a != s b <;> simp [hs]

private theorem pathCost_mono {α : Type*} (f g : α → α → ℝ) (h : ∀ u v, f u v ≤ g u v)
    (a : α) (l : List α) (z : α) :
    pathCost f a l z ≤ pathCost g a l z := by
  induction l generalizing a with
  | nil => exact h a z
  | cons b l ih => exact add_le_add (h a b) (ih b)

private theorem cutX_le_cost {m : ℕ} (u v : V m) :
    (if cutX u != cutX v then (1 : ℝ) else 0) ≤ cost u v := by
  cases u <;> cases v <;> simp [cutX, cost]

/-- The count of `cutX` crossings is less than or equal to the path cost. -/
theorem crossing_cutX_le_pathCost {m : ℕ} (a : V m) (l : List (V m)) (z : V m) :
    (crossing cutX a l z : ℝ) ≤ pathCost cost a l z := by
  rw [← pathCost_cut_eq_crossing]
  exact pathCost_mono _ _ cutX_le_cost a l z

/-- Each Hamiltonian tour has a minimum cost of `2`. -/
theorem two_le_tourCost {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l) :
    (2 : ℝ) ≤ pathCost cost r l r := by
  have h1 : (2 : ℝ) ≤ (crossing cutX r l r : ℝ) := by
    exact_mod_cast two_le_crossing_cutX ht
  exact h1.trans (crossing_cutX_le_pathCost r l r)

/-- The tour `optTour m` has minimum cost for the anchor `V.x false`. -/
theorem optTour_optimal (m : ℕ) :
    ∀ l' : List (V m), IsTour (V.x false) l' →
      pathCost cost (V.x false) (optTour m) (V.x false) ≤
        pathCost cost (V.x false) l' (V.x false) := by
  intro l' ht'
  rw [optTour_cost]
  exact two_le_tourCost ht'

private theorem rotate_isTour {α : Type*} (a b : α) (p q : List α)
    (h : IsTour a (p ++ b :: q)) : IsTour b (q ++ a :: p) := by
  have hd : (a :: (p ++ b :: q)).Nodup := List.nodup_cons.mpr ⟨h.2.1, h.1⟩
  have hp : (a :: (p ++ b :: q)).Perm (b :: (q ++ a :: p)) := by
    change ((a :: p) ++ (b :: q)).Perm ((b :: q) ++ (a :: p))
    exact List.perm_append_comm
  obtain ⟨hno, hl⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hd)
  refine ⟨hl, hno, fun v => ?_⟩
  exact List.mem_cons.mp (hp.mem_iff.mp (List.mem_cons.mpr (h.2.2 v)))

/-- Each anchor has a tour of cost `2`. -/
theorem exists_cost_two_tour (m : ℕ) (r : V m) :
    ∃ l, IsTour r l ∧ pathCost cost r l r = 2 := by
  by_cases hr : r = V.x false
  · subst hr
    exact ⟨optTour m, optTour_isTour m, optTour_cost m⟩
  · have hmem : r ∈ optTour m := ((optTour_isTour m).2.2 r).resolve_left hr
    obtain ⟨p, q, heq⟩ := List.append_of_mem hmem
    have ht : IsTour (V.x false) (p ++ r :: q) := heq ▸ optTour_isTour m
    refine ⟨q ++ V.x false :: p, rotate_isTour (V.x false) r p q ht, ?_⟩
    rw [← SelectedCutTours.rotate_cost cost (V.x false) r p q, ← heq]
    exact optTour_cost m

/-- Each optimal tour has cost `2`. -/
theorem optimal_tour_cost {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost cost r l r ≤ pathCost cost r l' r) :
    pathCost cost r l r = 2 := by
  obtain ⟨l₀, ht₀, hc₀⟩ := exists_cost_two_tour m r
  exact le_antisymm ((ho l₀ ht₀).trans_eq hc₀) (two_le_tourCost ht)

/-- Each optimal tour crosses `cutX` two times. -/
theorem optimal_tour_crossing_cutX {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost cost r l r ≤ pathCost cost r l' r) :
    crossing cutX r l r = 2 := by
  have hlo : 2 ≤ crossing cutX r l r := two_le_crossing_cutX ht
  have hhi : (crossing cutX r l r : ℝ) ≤ 2 := by
    calc
      (crossing cutX r l r : ℝ) ≤ pathCost cost r l r := crossing_cutX_le_pathCost r l r
      _ = 2 := optimal_tour_cost ht ho
  have hhiNat : crossing cutX r l r ≤ 2 := by exact_mod_cast hhi
  omega

private theorem pathCost_nonneg {α : Type*} (f : α → α → ℝ)
    (hnn : ∀ u v, 0 ≤ f u v) (a : α) (l : List α) (z : α) :
    0 ≤ pathCost f a l z := by
  induction l generalizing a with
  | nil => exact hnn a z
  | cons b l ih => exact add_nonneg (hnn a b) (ih b)

private theorem pathCost_nonneg_eq_zero_imp {α : Type*} (f : α → α → ℝ)
    (hnn : ∀ u v, 0 ≤ f u v) (a : α) (l : List α) (z : α)
    (hz : pathCost f a l z = 0) :
    ∀ e ∈ arcs a l z, f e.1 e.2 = 0 := by
  induction l generalizing a with
  | nil =>
    intro e he
    simp only [arcs_nil, List.mem_singleton] at he
    subst he
    exact hz
  | cons b l ih =>
    have hrest : 0 ≤ pathCost f b l z := pathCost_nonneg f hnn b l z
    have hab : f a b = 0 := by
      rw [pathCost] at hz
      linarith only [hnn a b, hrest, hz]
    have htail : pathCost f b l z = 0 := by
      rw [pathCost] at hz
      linarith only [hab, hz]
    intro e he
    rw [arcs_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hab
    · exact ih b htail e he

/-- Each arc of an optimal tour has cost equal to the `cutX` indicator. -/
theorem optimal_tour_arc_cost_eq_cutX {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost cost r l r ≤ pathCost cost r l' r)
    {u v : V m} (he : (u, v) ∈ arcs r l r) :
    cost u v = if cutX u != cutX v then 1 else 0 := by
  let excess : V m → V m → ℝ := fun a b => cost a b - (if cutX a != cutX b then 1 else 0)
  have hnn : ∀ a b : V m, 0 ≤ excess a b := by
    intro a b
    dsimp [excess]
    linarith only [cutX_le_cost a b]
  have hzero : pathCost excess r l r = 0 := by
    dsimp [excess]
    rw [TSPRealTours.pathCost_sub, pathCost_cut_eq_crossing,
      optimal_tour_cost ht ho, optimal_tour_crossing_cutX ht ho]
    norm_num
  have huv := pathCost_nonneg_eq_zero_imp excess hnn r l r hzero (u, v) he
  dsimp [excess] at huv
  linarith only [huv]

/-- No arc of an optimal tour has cost `2`. -/
theorem optimal_tour_no_cost_two {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost cost r l r ≤ pathCost cost r l' r)
    {u v : V m} (he : (u, v) ∈ arcs r l r) :
    cost u v ≠ 2 := by
  rw [optimal_tour_arc_cost_eq_cutX ht ho he]
  split_ifs <;> norm_num

/-- In an optimal tour, each dirty vertex connects only to vertices in `Y`. -/
theorem optimal_tour_dirty_neighbors {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost cost r l r ≤ pathCost cost r l' r)
    {u v : V m} (he : (u, v) ∈ arcs r l r) :
    (u ∈ dirtySet m → ∃ j : Fin (m + 1), v = V.y j) ∧
    (v ∈ dirtySet m → ∃ j : Fin (m + 1), u = V.y j) := by
  have hno := optimal_tour_no_cost_two ht ho he
  constructor
  · intro hu
    obtain ⟨i, rfl⟩ := mem_dirtySet.mp hu
    cases v with
    | x b => exact (hno rfl).elim
    | d k => exact (hno rfl).elim
    | y j => exact ⟨j, rfl⟩
  · intro hv
    obtain ⟨i, rfl⟩ := mem_dirtySet.mp hv
    cases u with
    | x b => exact (hno rfl).elim
    | d k => exact (hno rfl).elim
    | y j => exact ⟨j, rfl⟩

/-- In an optimal tour, each arc that crosses `cutX` connects `X` and `Y`. -/
theorem optimal_tour_cutX_edges {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost cost r l r ≤ pathCost cost r l' r)
    {u v : V m} (he : (u, v) ∈ arcs r l r) (hc : cutX u ≠ cutX v) :
    ((∃ b : Bool, u = V.x b) ∧ (∃ j : Fin (m + 1), v = V.y j)) ∨
    ((∃ j : Fin (m + 1), u = V.y j) ∧ (∃ b : Bool, v = V.x b)) := by
  have hno := optimal_tour_no_cost_two ht ho he
  cases u with
  | x b =>
    cases v with
    | x b' => exact (hc rfl).elim
    | d k => exact (hno rfl).elim
    | y j => exact Or.inl ⟨⟨b, rfl⟩, ⟨j, rfl⟩⟩
  | d i =>
    cases v with
    | x b => exact (hno rfl).elim
    | d k => exact (hc rfl).elim
    | y j => exact (hc rfl).elim
  | y j =>
    cases v with
    | x b => exact Or.inr ⟨⟨j, rfl⟩, ⟨b, rfl⟩⟩
    | d k => exact (hc rfl).elim
    | y j' => exact (hc rfl).elim

private theorem pathCost_add {α : Type*} (f g : α → α → ℝ) (a : α) (l : List α) (z : α) :
    pathCost (fun u v => f u v + g u v) a l z = pathCost f a l z + pathCost g a l z := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [pathCost, ih]
    ring

private theorem pathCost_const_mul {α : Type*} (k : ℝ) (f : α → α → ℝ) (a : α) (l : List α)
    (z : α) :
    pathCost (fun u v => k * f u v) a l z = k * pathCost f a l z := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [pathCost, ih]
    ring

private theorem sum_dirtyInd_eq_filter_length {m : ℕ} (xs : List (V m)) :
    (xs.map (fun v => if isDirty v then (1 : ℝ) else 0)).sum = ((xs.filter isDirty).length : ℝ) := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    cases hv : isDirty v <;> simp [hv, ih, add_comm]

private theorem tour_dirty_sum {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l) :
    pathCost (fun u v => (if isDirty u then (1 : ℝ) else 0) + (if isDirty v then 1 else 0))
      r l r = 2 * (m : ℝ) := by
  let p : V m → ℝ := fun v => if isDirty v then 1 else 0
  have hpot : pathCost (fun u v => p u + p v) r l r = 2 * ((r :: l).map p).sum := by
    rw [TSPRealTours.pathCost_potential, List.map_cons, List.sum_cons]
    ring
  rw [hpot, sum_dirtyInd_eq_filter_length]
  have hnd : ((r :: l).filter isDirty).Nodup :=
    (List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩).filter isDirty
  have hset : ((r :: l).filter isDirty).toFinset = dirtySet m := by
    ext v
    simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, mem_dirtySet_iff_isDirty]
    exact ⟨fun h => h.2, fun h => ⟨ht.2.2 v, h⟩⟩
  have hlen : ((r :: l).filter isDirty).length = m := by
    rw [← List.toFinset_card_of_nodup hnd, hset, dirtySet_card]
  rw [hlen]

private theorem edge_crossing_ineq {m : ℕ} (u v : V m) :
    ((if isDirty u then (1 : ℝ) else 0) + (if isDirty v then 1 else 0)) +
      3 * (if cutX u != cutX v then (1 : ℝ) else 0) ≤
    (if cutS u != cutS v then (1 : ℝ) else 0) + 2 * cost u v := by
  cases u <;> cases v <;> simp [isDirty, cutX, cutS, cost] <;> norm_num

/-- Each tour obeys a linear inequality between `cutS`, `cutX`, and `cost`. -/
theorem tour_crossing_linear_bound {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l) :
    2 * (m : ℝ) + 3 * (crossing cutX r l r : ℝ) ≤
      (crossing cutS r l r : ℝ) + 2 * pathCost cost r l r := by
  have h := pathCost_mono _ _ (@edge_crossing_ineq m) r l r
  rw [pathCost_add (fun u v => (if isDirty u then (1 : ℝ) else 0) + (if isDirty v then 1 else 0)),
    pathCost_add (fun u v => if cutS u != cutS v then (1 : ℝ) else 0),
    pathCost_const_mul, pathCost_const_mul,
    tour_dirty_sum ht, pathCost_cut_eq_crossing, pathCost_cut_eq_crossing] at h
  exact h

/-- Each optimal tour crosses `(S, T)` `2 * m + 2` times. -/
theorem optimal_tour_crossing_eq {m : ℕ} {r : V m} {l : List (V m)} (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost cost r l r ≤ pathCost cost r l' r) :
    crossing cutS r l r = 2 * m + 2 := by
  have hup : crossing cutS r l r ≤ 2 * m + 2 := by
    simpa [dirtySet_card] using
      SelectedCutTours.crossing_bound cost cost_symm cutS r l ht (dirtySet m)
        (clean_exchange m) ho
  have hlin := tour_crossing_linear_bound ht
  rw [optimal_tour_cost ht ho, optimal_tour_crossing_cutX ht ho] at hlin
  have hloR : (2 * m + 2 : ℝ) ≤ (crossing cutS r l r : ℝ) := by
    push_cast at hlin ⊢
    linarith only [hlin]
  have hlo : 2 * m + 2 ≤ crossing cutS r l r := by exact_mod_cast hloR
  omega

/-- The `2 * m + 2` dirty-vertex bound is tight for each `m`. -/
theorem dirty_bound_sharp (m : ℕ) :
    (dirtySet m).card = m ∧
    (∀ u v : V m, cost u v = cost v u) ∧
    (∀ a b x y : V m, cutS a = false → cutS x = false → cutS b = true → cutS y = true →
      a ∉ dirtySet m → b ∉ dirtySet m → x ∉ dirtySet m → y ∉ dirtySet m →
      a ≠ x → b ≠ y → cost a x + cost b y < cost a b + cost x y) ∧
    IsTour (V.x false) (optTour m) ∧
    (∀ l' : List (V m), IsTour (V.x false) l' →
      pathCost cost (V.x false) (optTour m) (V.x false) ≤
        pathCost cost (V.x false) l' (V.x false)) ∧
    crossing cutS (V.x false) (optTour m) (V.x false) = 2 * (dirtySet m).card + 2 := by
  refine ⟨dirtySet_card m, cost_symm, clean_exchange m, optTour_isTour m, optTour_optimal m, ?_⟩
  rw [optTour_crossing, dirtySet_card]

#print axioms dirtySet_card
#print axioms cost_symm
#print axioms clean_exchange
#print axioms optTour_isTour
#print axioms optTour_cost
#print axioms optTour_crossing
#print axioms two_le_crossing_cutX
#print axioms two_le_tourCost
#print axioms optTour_optimal
#print axioms optimal_tour_cost
#print axioms optimal_tour_crossing_cutX
#print axioms optimal_tour_no_cost_two
#print axioms optimal_tour_dirty_neighbors
#print axioms optimal_tour_cutX_edges
#print axioms optimal_tour_crossing_eq
#print axioms dirty_bound_sharp

end SharpDirty
