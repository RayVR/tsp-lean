import RealTourExchange
import SelectedCutTours
import Mathlib.Data.List.Perm.Basic

namespace PathMinimum

open Finset TSPRealTours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum the edge costs between adjacent vertices of a list. -/
def listCost (c : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: l => c u v + listCost c (v :: l)

/-- All orders of a finite vertex set. -/
noncomputable def orders (C : Finset V) : Finset (List V) :=
  C.toList.permutations.toFinset

/-- Orders with the specified first and last vertices. -/
noncomputable def paths (C : Finset V) (a b : V) : Finset (List V) :=
  (orders C).filter fun l => l.head? = some a ∧ l.getLast? = some b

/-- A positive bound for each absolute edge cost. -/
noncomputable def edgeBound (c : V → V → ℝ) : ℝ :=
  1 + ∑ e : V × V, |c e.1 e.2|

/-- The sentinel exceeds each simple path cost. -/
noncomputable def sentinel (c : V → V → ℝ) : ℝ :=
  (4 * Fintype.card V + 5) * edgeBound c

/-- Minimum path cost, with a sentinel when no specified path exists. -/
noncomputable def best (c : V → V → ℝ) (C : Finset V) (a b : V) : ℝ :=
  (insert (sentinel c) ((paths C a b).image (listCost c))).min'
    (insert_nonempty _ _)

omit [Fintype V] in
theorem mem_orders {C : Finset V} {l : List V} :
    l ∈ orders C ↔ l.Perm C.toList := by
  simp [orders]

omit [Fintype V] in
theorem mem_paths {C : Finset V} {a b : V} {l : List V} :
    l ∈ paths C a b ↔
      l.Perm C.toList ∧ l.head? = some a ∧ l.getLast? = some b := by
  simp [paths, mem_orders]

omit [DecidableEq V] in
private theorem edgeBound_pos (c : V → V → ℝ) : 0 < edgeBound c := by
  unfold edgeBound
  have hsum : 0 ≤ ∑ e : V × V, |c e.1 e.2| := sum_nonneg fun _ _ => abs_nonneg _
  linarith

omit [DecidableEq V] in
private theorem abs_cost_lt_edgeBound (c : V → V → ℝ) (u v : V) :
    |c u v| < edgeBound c := by
  have hle : |c u v| ≤ ∑ e : V × V, |c e.1 e.2| := by
    exact single_le_sum (s := univ) (f := fun e : V × V => |c e.1 e.2|)
      (fun _ _ => abs_nonneg _) (mem_univ (u, v))
  unfold edgeBound
  linarith

omit [DecidableEq V] in
private theorem abs_listCost_le (c : V → V → ℝ) (l : List V) :
    |listCost c l| ≤ (l.length : ℝ) * edgeBound c := by
  induction l with
  | nil => simp [listCost]
  | cons u l ih =>
      cases l with
      | nil => simp [listCost, (edgeBound_pos c).le]
      | cons v l =>
          have hc := (abs_cost_lt_edgeBound c u v).le
          have ht := ih
          change |c u v + listCost c (v :: l)| ≤
            ((u :: v :: l).length : ℝ) * edgeBound c
          calc
            |c u v + listCost c (v :: l)| ≤ |c u v| + |listCost c (v :: l)| := abs_add _ _
            _ ≤ edgeBound c + ((v :: l).length : ℝ) * edgeBound c := add_le_add hc ht
            _ = ((u :: v :: l).length : ℝ) * edgeBound c := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              ring

private theorem path_length_le_card {C : Finset V} {a b : V} {l : List V}
    (hl : l ∈ paths C a b) : l.length ≤ Fintype.card V := by
  have hp := (mem_paths.mp hl).1
  rw [hp.length_eq, Finset.length_toList]
  exact C.card_le_univ

private theorem listCost_bounds {c : V → V → ℝ} {C : Finset V} {a b : V}
    {l : List V} (hl : l ∈ paths C a b) :
    -(Fintype.card V : ℝ) * edgeBound c ≤ listCost c l ∧
      listCost c l ≤ (Fintype.card V : ℝ) * edgeBound c := by
  have habs := abs_listCost_le c l
  have hlen : (l.length : ℝ) ≤ Fintype.card V := by exact_mod_cast path_length_le_card hl
  have hK := (edgeBound_pos c).le
  have hbound : |listCost c l| ≤ (Fintype.card V : ℝ) * edgeBound c :=
    habs.trans (mul_le_mul_of_nonneg_right hlen hK)
  constructor
  · simpa only [neg_mul] using (abs_le.mp hbound).1
  · exact (abs_le.mp hbound).2

omit [DecidableEq V] in
private theorem sentinel_pos (c : V → V → ℝ) : 0 < sentinel c := by
  unfold sentinel
  have hn : (0 : ℝ) < 4 * (Fintype.card V : ℝ) + 5 := by positivity
  exact mul_pos hn (edgeBound_pos c)

private theorem best_le_path {c : V → V → ℝ} {C : Finset V} {a b : V}
    {l : List V} (hl : l ∈ paths C a b) : best c C a b ≤ listCost c l := by
  unfold best
  apply min'_le
  exact mem_insert_of_mem (mem_image_of_mem _ hl)

private theorem best_lower (c : V → V → ℝ) (C : Finset V) (a b : V) :
    -(Fintype.card V : ℝ) * edgeBound c ≤ best c C a b := by
  unfold best
  apply le_min'
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · have hn : -(Fintype.card V : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
    exact (mul_nonpos_of_nonpos_of_nonneg hn (edgeBound_pos c).le).trans
      (sentinel_pos c).le
  · obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
    exact (listCost_bounds hl).1

private theorem best_eq_sentinel_of_paths_eq_empty (c : V → V → ℝ)
    (C : Finset V) (a b : V) (h : paths C a b = ∅) :
    best c C a b = sentinel c := by
  simp [best, h]

private theorem exists_path_of_best_lt_sentinel {c : V → V → ℝ}
    {C : Finset V} {a b : V} (h : best c C a b < sentinel c) :
    ∃ l ∈ paths C a b, listCost c l = best c C a b := by
  have hm := min'_mem (insert (sentinel c) ((paths C a b).image (listCost c)))
    (insert_nonempty _ _)
  change best c C a b ∈ insert (sentinel c) ((paths C a b).image (listCost c)) at hm
  rcases mem_insert.mp hm with hm | hm
  · exfalso
    exact (ne_of_lt h) hm
  · obtain ⟨l, hl, heq⟩ := mem_image.mp hm
    exact ⟨l, hl, heq⟩

omit [Fintype V] in
private theorem mem_orders_iff {C : Finset V} {l : List V} :
    l ∈ orders C ↔ l.Nodup ∧ l.toFinset = C := by
  rw [mem_orders]
  constructor
  · intro hp
    exact ⟨(hp.nodup_iff).mpr C.nodup_toList, by
      apply Finset.ext
      intro x
      simpa using hp.mem_iff⟩
  · rintro ⟨hn, hs⟩
    apply (List.perm_ext_iff_of_nodup hn C.nodup_toList).mpr
    intro x
    rw [← List.mem_toFinset, hs]
    simp

omit [Fintype V] in
private theorem path_nodup {C : Finset V} {a b : V} {l : List V}
    (hl : l ∈ paths C a b) : l.Nodup :=
  (mem_orders_iff.mp ((mem_paths.mp hl).1 |> mem_orders.mpr)).1

omit [Fintype V] in
private theorem path_toFinset {C : Finset V} {a b : V} {l : List V}
    (hl : l ∈ paths C a b) : l.toFinset = C :=
  (mem_orders_iff.mp ((mem_paths.mp hl).1 |> mem_orders.mpr)).2

omit [Fintype V] [DecidableEq V] in
private theorem listCost_cons_of_head (c : V → V → ℝ) (u v : V) (l : List V)
    (h : l.head? = some v) :
    listCost c (u :: l) = c u v + listCost c l := by
  cases l with
  | nil => simp at h
  | cons x l =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst x
      rfl

omit [Fintype V] [DecidableEq V] in
theorem listCost_append (c : V → V → ℝ) (p q : List V) (u v : V)
    (hp : p.getLast? = some u) (hq : q.head? = some v) :
    listCost c (p ++ q) = listCost c p + c u v + listCost c q := by
  induction p with
  | nil => simp at hp
  | cons x p ih =>
      cases p with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hp
          subst x
          simpa [listCost] using listCost_cons_of_head c u v q hq
      | cons y p =>
          have ht : (y :: p).getLast? = some u := by simpa using hp
          rw [List.cons_append]
          change c x y + listCost c ((y :: p) ++ q) =
            c x y + listCost c (y :: p) + c u v + listCost c q
          rw [ih ht]
          ring

omit [Fintype V] [DecidableEq V] in
private theorem listCost_reverse (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u)
    (l : List V) : listCost c l.reverse = listCost c l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
      cases l with
      | nil => rfl
      | cons v l =>
          rw [List.reverse_cons]
          have hlast : (v :: l).reverse.getLast? = some v := by simp
          have hhead : [u].head? = some u := rfl
          rw [listCost_append c _ _ v u hlast hhead, ih, hs v u]
          simp only [listCost, add_zero]
          ring

omit [DecidableEq V] in
private theorem sentinel_gt_path_bound (c : V → V → ℝ) :
    (Fintype.card V : ℝ) * edgeBound c < sentinel c := by
  unfold sentinel
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hK := edgeBound_pos c
  nlinarith

private theorem exists_best_of_path {c : V → V → ℝ} {C : Finset V} {a b : V}
    {l : List V} (hl : l ∈ paths C a b) :
    ∃ m ∈ paths C a b, listCost c m = best c C a b := by
  apply exists_path_of_best_lt_sentinel
  exact (best_le_path hl).trans_lt
    ((listCost_bounds hl).2.trans_lt (sentinel_gt_path_bound c))

omit [Fintype V] in
private theorem reverse_mem_paths {C : Finset V} {a b : V} {l : List V}
    (hl : l ∈ paths C a b) : l.reverse ∈ paths C b a := by
  obtain ⟨hp, hhead, hlast⟩ := mem_paths.mp hl
  apply mem_paths.mpr
  refine ⟨(List.reverse_perm l).trans hp, ?_, ?_⟩
  · simpa using hlast
  · simpa using hhead

/-- The one-vertex path has zero minimum cost. -/
theorem best_singleton (c : V → V → ℝ) (v : V) : best c {v} v v = 0 := by
  have hpaths : paths ({v} : Finset V) v v = {[v]} := by
    ext l
    rw [mem_paths]
    simp only [Finset.toList_singleton, List.perm_singleton, List.head?_eq_some_iff,
      List.getLast?_eq_some_iff, mem_singleton]
    constructor
    · rintro ⟨rfl, _, _⟩
      rfl
    · rintro rfl
      simp
  apply le_antisymm
  · have hl : [v] ∈ paths ({v} : Finset V) v v := by rw [hpaths]; simp
    simpa [listCost] using best_le_path (c := c) hl
  · unfold best
    apply le_min'
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (sentinel_pos c).le
    · obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
      rw [hpaths] at hl
      have hl' : l = [v] := by simpa using hl
      subst l
      rfl

/-- For symmetric costs, the two endpoint orders give the same minimum cost. -/
theorem best_symm (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u)
    (C : Finset V) (a b : V) : best c C a b = best c C b a := by
  by_cases h : (paths C a b).Nonempty
  · obtain ⟨l, hl⟩ := h
    obtain ⟨p, hp, hpcost⟩ := exists_best_of_path (c := c) hl
    have hpr := reverse_mem_paths hp
    have hle : best c C b a ≤ best c C a b := by
      rw [← hpcost, ← listCost_reverse c hs p]
      exact best_le_path hpr
    obtain ⟨q, hq, hqcost⟩ := exists_best_of_path (c := c) hpr
    have hqr := reverse_mem_paths hq
    have hge : best c C a b ≤ best c C b a := by
      rw [← hqcost, ← listCost_reverse c hs q]
      exact best_le_path hqr
    exact le_antisymm hge hle
  · have hab : paths C a b = ∅ := not_nonempty_iff_eq_empty.mp h
    have hba : paths C b a = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro h'
      obtain ⟨l, hl⟩ := h'
      exact h ⟨l.reverse, reverse_mem_paths hl⟩
    rw [best_eq_sentinel_of_paths_eq_empty c C a b hab,
      best_eq_sentinel_of_paths_eq_empty c C b a hba]

omit [Fintype V] in
private theorem path_of_mem_ne {C : Finset V} {a b : V}
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    a :: (((C.erase a).erase b).toList ++ [b]) ∈ paths C a b := by
  let m := ((C.erase a).erase b).toList
  have ham : a ∉ m := by simp [m]
  have hbm : b ∉ m := by simp [m]
  have hmn : m.Nodup := Finset.nodup_toList _
  have hn : (a :: (m ++ [b])).Nodup := by
    rw [List.nodup_cons]
    refine ⟨by simp [ham, hab], List.Nodup.append hmn (by simp) ?_⟩
    intro x hx hxb
    simp only [List.mem_singleton] at hxb
    subst x
    exact hbm hx
  have hs : (a :: (m ++ [b])).toFinset = C := by
    ext x
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all [m]
  apply mem_paths.mpr
  refine ⟨mem_orders.mp (mem_orders_iff.mpr ⟨hn, hs⟩), rfl, ?_⟩
  change (a :: (m ++ [b])).getLast? = some b
  rw [show a :: (m ++ [b]) = (a :: m) ++ [b] by rfl,
    List.getLast?_append_of_ne_nil (a :: m) (by simp)]
  rfl

omit [Fintype V] in
private theorem append_mem_paths {A B : Finset V} {a u v b : V}
    (hAB : Disjoint A B) {p q : List V}
    (hp : p ∈ paths A a u) (hq : q ∈ paths B v b) :
    p ++ q ∈ paths (A ∪ B) a b := by
  have hpn := path_nodup hp
  have hqn := path_nodup hq
  have hn : (p ++ q).Nodup := by
    apply List.Nodup.append hpn hqn
    intro x hxp hxq
    exact Finset.disjoint_left.mp hAB (path_toFinset hp ▸ List.mem_toFinset.mpr hxp)
      (path_toFinset hq ▸ List.mem_toFinset.mpr hxq)
  have hs : (p ++ q).toFinset = A ∪ B := by
    simp only [List.toFinset_append, path_toFinset hp, path_toFinset hq]
  obtain ⟨_, hpa, _⟩ := mem_paths.mp hp
  obtain ⟨_, _, hqb⟩ := mem_paths.mp hq
  have hpne : p ≠ [] := by intro h; simp [h] at hpa
  have hqne : q ≠ [] := by intro h; simp [h] at hqb
  apply mem_paths.mpr
  refine ⟨mem_orders.mp (mem_orders_iff.mpr ⟨hn, hs⟩), ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil p hpne]
    exact hpa
  · rw [List.getLast?_append_of_ne_nil p hqne]
    exact hqb

private theorem best_upper_of_path {c : V → V → ℝ} {C : Finset V} {a b : V}
    {l : List V} (hl : l ∈ paths C a b) :
    best c C a b ≤ (Fintype.card V : ℝ) * edgeBound c :=
  (best_le_path hl).trans (listCost_bounds hl).2

/-- The cost of two disjoint minimum paths plus a link bounds the cost of a combined path. -/
theorem best_union_le (c : V → V → ℝ) {A B : Finset V} {a u v b : V}
    (hAB : Disjoint A B) (ha : a ∈ A) (_hu : u ∈ A) (_hv : v ∈ B) (hb : b ∈ B) :
    best c (A ∪ B) a b ≤ best c A a u + c u v + best c B v b := by
  have hab : a ≠ b := fun h =>
    Finset.disjoint_left.mp hAB ha (h ▸ hb)
  have hall := path_of_mem_ne (C := A ∪ B) (mem_union_left B ha)
    (mem_union_right A hb) hab
  have hunion := best_upper_of_path (c := c) hall
  by_cases hp : (paths A a u).Nonempty
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨p, hp, hpcost⟩ := exists_best_of_path (c := c) hp
    by_cases hq : (paths B v b).Nonempty
    · obtain ⟨q, hq⟩ := hq
      obtain ⟨q, hq, hqcost⟩ := exists_best_of_path (c := c) hq
      have hpLast := (mem_paths.mp hp).2.2
      have hqHead := (mem_paths.mp hq).2.1
      have happ := append_mem_paths hAB hp hq
      calc
        best c (A ∪ B) a b ≤ listCost c (p ++ q) := best_le_path happ
        _ = listCost c p + c u v + listCost c q :=
          listCost_append c p q u v hpLast hqHead
        _ = best c A a u + c u v + best c B v b := by rw [hpcost, hqcost]
    · have hqempty : paths B v b = ∅ := not_nonempty_iff_eq_empty.mp hq
      rw [best_eq_sentinel_of_paths_eq_empty c B v b hqempty]
      have hpLower := best_lower c A a u
      have hcLower := (abs_lt.mp (abs_cost_lt_edgeBound c u v)).1.le
      unfold sentinel
      have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      have hK := edgeBound_pos c
      nlinarith
  · have hpempty : paths A a u = ∅ := not_nonempty_iff_eq_empty.mp hp
    rw [best_eq_sentinel_of_paths_eq_empty c A a u hpempty]
    have hqLower := best_lower c B v b
    have hcLower := (abs_lt.mp (abs_cost_lt_edgeBound c u v)).1.le
    unfold sentinel
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hK := edgeBound_pos c
    nlinarith

omit [Fintype V] [DecidableEq V] in
theorem pathCost_of_head_last (c : V → V → ℝ) (x a b z : V) (l : List V)
    (hhead : l.head? = some a) (hlast : l.getLast? = some b) :
    pathCost c x l z = c x a + listCost c l + c b z := by
  induction l generalizing x a with
  | nil => simp at hhead
  | cons u l ih =>
      cases l with
      | nil =>
          simp only [List.head?_singleton, Option.some.injEq] at hhead
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst u
          subst b
          simp [pathCost, listCost]
      | cons v l =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst u
          have htailLast : (v :: l).getLast? = some b := by simpa using hlast
          have htailHead : (v :: l).head? = some v := rfl
          change c x a + pathCost c a (v :: l) z =
            c x a + (c a v + listCost c (v :: l)) + c b z
          rw [ih a v htailHead htailLast]
          ring

omit [DecidableEq V] in
private theorem abs_pathCost_le (c : V → V → ℝ) (x : V) (l : List V) (z : V) :
    |pathCost c x l z| ≤ ((l.length + 1 : ℕ) : ℝ) * edgeBound c := by
  induction l generalizing x with
  | nil =>
      have h := (abs_cost_lt_edgeBound c x z).le
      simpa [pathCost] using h
  | cons y l ih =>
      have hxy := (abs_cost_lt_edgeBound c x y).le
      calc
        |pathCost c x (y :: l) z| = |c x y + pathCost c y l z| := rfl
        _ ≤ |c x y| + |pathCost c y l z| := abs_add _ _
        _ ≤ edgeBound c + (((l.length + 1 : ℕ) : ℝ) * edgeBound c) :=
          add_le_add hxy (ih y)
        _ = ((((y :: l).length + 1 : ℕ) : ℝ) * edgeBound c) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

private theorem isTour_of_order {C : Finset V} {r : V} {l : List V}
    (hC : C = univ.erase r) (hl : l ∈ orders C) : IsTour r l := by
  have hdata := mem_orders_iff.mp hl
  refine ⟨hdata.1, ?_, ?_⟩
  · intro hr
    have : r ∈ C := by
      rw [← hdata.2]
      exact List.mem_toFinset.mpr hr
    rw [hC] at this
    simp at this
  · intro v
    by_cases hvr : v = r
    · exact Or.inl hvr
    · apply Or.inr
      apply List.mem_toFinset.mp
      rw [hdata.2, hC]
      simp [hvr]

omit [DecidableEq V] in
private theorem tourCost_upper (c : V → V → ℝ) (C : Finset V) (r : V) :
    pathCost c r C.toList r ≤ ((Fintype.card V + 1 : ℕ) : ℝ) * edgeBound c := by
  have habs := abs_pathCost_le c r C.toList r
  have hlen : C.toList.length + 1 ≤ Fintype.card V + 1 := by
    simp only [Finset.length_toList]
    exact Nat.add_le_add_right C.card_le_univ 1
  have hcast : ((C.toList.length + 1 : ℕ) : ℝ) ≤
      ((Fintype.card V + 1 : ℕ) : ℝ) := by
    exact_mod_cast hlen
  exact (le_abs_self _).trans
    (habs.trans (mul_le_mul_of_nonneg_right hcast (edgeBound_pos c).le))

/-- A minimum path through the non-anchor vertices closes to a tour. -/
theorem exists_tour_le_best (c : V → V → ℝ) {C : Finset V} {r a b : V}
    (hC : C = univ.erase r) :
    ∃ l : List V, IsTour r l ∧
      pathCost c r l r ≤ c r a + best c C a b + c b r := by
  by_cases hp : (paths C a b).Nonempty
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨l, hl, hlcost⟩ := exists_best_of_path (c := c) hp
    refine ⟨l, isTour_of_order hC (mem_orders.mpr (mem_paths.mp hl).1), ?_⟩
    rw [pathCost_of_head_last c r a b r l (mem_paths.mp hl).2.1
      (mem_paths.mp hl).2.2, hlcost]
  · have hpempty : paths C a b = ∅ := not_nonempty_iff_eq_empty.mp hp
    rw [best_eq_sentinel_of_paths_eq_empty c C a b hpempty]
    refine ⟨C.toList, isTour_of_order hC (mem_orders.mpr (List.Perm.refl _)), ?_⟩
    have htour := tourCost_upper c C r
    have hra := (abs_lt.mp (abs_cost_lt_edgeBound c r a)).1.le
    have hbr := (abs_lt.mp (abs_cost_lt_edgeBound c b r)).1.le
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hK := edgeBound_pos c
    have hncast : ((Fintype.card V + 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) + 1 := by
      push_cast
      rfl
    rw [hncast] at htour
    unfold sentinel
    nlinarith

#print axioms best
#print axioms listCost_append
#print axioms pathCost_of_head_last
#print axioms best_singleton
#print axioms best_symm
#print axioms best_union_le
#print axioms exists_tour_le_best

end PathMinimum
