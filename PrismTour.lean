import SelectedCutTours

namespace PrismTour
open TSPRealTours SelectedCutTours

section Construction

variable {I : Type*}

/-- The five cities that follow `(i, 0, false)` in prism `i`. -/
def prismTail (i : I) : List (I × (Fin 3 × Bool)) :=
  [(i, 0, true), (i, 1, true), (i, 1, false), (i, 2, true), (i, 2, false)]

/-- The six-city order in prism `i`. -/
def prismBlock (i : I) : List (I × (Fin 3 × Bool)) :=
  (i, 0, false) :: prismTail i

/-- Expand a block tour with anchor `r` into a prism tour with anchor `(r, 0, false)`. -/
def expand (r : I) (l : List I) : List (I × (Fin 3 × Bool)) :=
  prismTail r ++ l.flatMap prismBlock

private theorem mem_prismBlock_iff (i : I) (v : I × (Fin 3 × Bool)) :
    v ∈ prismBlock i ↔ v.1 = i := by
  rcases v with ⟨a, j, b⟩
  constructor
  · intro hv
    simp only [prismBlock, prismTail, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h | h | h | h <;> cases h <;> rfl
  · rintro rfl
    fin_cases j <;> cases b <;> simp [prismBlock, prismTail]

private theorem prismBlock_nodup (i : I) : (prismBlock i).Nodup := by
  simp [prismBlock, prismTail]

/-- The expanded order is a Hamiltonian tour with anchor `(r, 0, false)`. -/
theorem isTour_expand {r : I} {l : List I} (ht : IsTour r l) :
    IsTour (r, 0, false) (expand r l) := by
  have hcons : (r, 0, false) :: expand r l = (r :: l).flatMap prismBlock := rfl
  have hnd : ((r :: l).flatMap prismBlock).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => prismBlock_nodup i, ?_⟩
    exact (List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩).imp fun hne v hv1 hv2 =>
      hne (((mem_prismBlock_iff _ v).mp hv1).symm.trans ((mem_prismBlock_iff _ v).mp hv2))
  rw [← hcons, List.nodup_cons] at hnd
  refine ⟨hnd.2, hnd.1, fun v => ?_⟩
  have hmem : v ∈ (r :: l).flatMap prismBlock :=
    List.mem_flatMap.mpr ⟨v.1, List.mem_cons.mpr (ht.2.2 v.1), (mem_prismBlock_iff v.1 v).mpr rfl⟩
  rw [← hcons, List.mem_cons] at hmem
  exact hmem

end Construction

section ExactCounts

variable {I : Type*}

private theorem crossing_split {V : Type*} (s : V → Bool) (a b z : V) (p q : List V) :
    crossing s a (p ++ b :: q) z = crossing s a p b + crossing s b q z := by
  induction p generalizing a with
  | nil => rfl
  | cons c p ih => simp only [List.cons_append, crossing, ih, Nat.add_assoc]

private theorem crossing_eq_sum_arcs {V : Type*} (s : V → Bool) (a z : V) (l : List V) :
    crossing s a l z = ((arcs a l z).map (fun e => if s e.1 != s e.2 then 1 else 0)).sum := by
  induction l generalizing a with
  | nil => simp [crossing]
  | cons b l ih => simp [crossing, ih]

private theorem crossing_expand (s : I × (Fin 3 × Bool) → Bool) (a z : I) (l : List I) :
    crossing s (a, 0, false) (expand a l) (z, 0, false) =
      ((arcs a l z).map (fun e =>
        crossing s (e.1, 0, false) (prismTail e.1) (e.2, 0, false))).sum := by
  induction l generalizing a with
  | nil => simp [expand]
  | cons b l ih =>
    have hsplit : expand a (b :: l) = prismTail a ++ (b, 0, false) :: expand b l := by
      simp [expand, prismBlock]
    rw [hsplit, crossing_split, ih, arcs_cons, List.map_cons, List.sum_cons]

private theorem list_sum_map_add {α : Type*} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_ite_nodup_mem [DecidableEq I] {xs : List I} (hnd : xs.Nodup)
    {i : I} (hm : i ∈ xs) (c : Nat) :
    (xs.map (fun x => if x = i then c else 0)).sum = c := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons] at hm
    rcases hm with rfl | hmem
    · have hzero : (xs.map (fun y => if y = i then c else 0)).sum = 0 := by
        refine List.sum_eq_zero ?_
        intro n hn
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
        have hne : y ≠ i := fun h => hnd.1 (h ▸ hy)
        simp [hne]
      simp [hzero]
    · have hne : x ≠ i := fun h => hnd.1 (h ▸ hmem)
      simp [hne, ih hnd.2 hmem]

private theorem sum_arcs_fst_ite [DecidableEq I] {r : I} {l : List I} (ht : IsTour r l)
    (i : I) (c : Nat) :
    ((arcs r l r).map (fun e => if e.1 = i then c else 0)).sum = c := by
  have hmap : (arcs r l r).map (fun e => if e.1 = i then c else 0) =
      ((arcs r l r).map Prod.fst).map (fun x => if x = i then c else 0) := by
    rw [List.map_map]; rfl
  rw [hmap]
  have hfst : (arcs r l r).map Prod.fst = r :: l := by
    unfold arcs
    exact List.map_fst_zip (by simp)
  rw [hfst]
  exact sum_ite_nodup_mem (List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩) (List.mem_cons.mpr (ht.2.2 i)) c

private theorem sum_arcs_snd_ite [DecidableEq I] {r : I} {l : List I} (ht : IsTour r l)
    (i : I) (c : Nat) :
    ((arcs r l r).map (fun e => if e.2 = i then c else 0)).sum = c := by
  have hmap : (arcs r l r).map (fun e => if e.2 = i then c else 0) =
      ((arcs r l r).map Prod.snd).map (fun x => if x = i then c else 0) := by
    rw [List.map_map]; rfl
  rw [hmap]
  have hsnd : (arcs r l r).map Prod.snd = l ++ [r] := by
    unfold arcs
    exact List.map_snd_zip (by simp)
  rw [hsnd]
  have hnd : (l ++ [r]).Nodup := by
    rw [List.nodup_append_comm]
    exact List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩
  have hmem : i ∈ l ++ [r] := by
    rw [List.mem_append, List.mem_singleton]
    exact (ht.2.2 i).symm
  exact sum_ite_nodup_mem hnd hmem c

/-- Each pair tooth cut has `crossing` equal to 2 on the expanded tour. -/
theorem crossing_tooth_expand [DecidableEq I] {r : I} {l : List I} (ht : IsTour r l)
    (i : I) (j : Fin 3) :
    crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = j))
      (r, 0, false) (expand r l) (r, 0, false) = 2 := by
  rw [crossing_expand]
  fin_cases j
  · change ((arcs r l r).map (fun e =>
      crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = 0))
        (e.1, 0, false) (prismTail e.1) (e.2, 0, false))).sum = 2
    have hblk : ∀ e : I × I,
        crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = 0))
          (e.1, 0, false) (prismTail e.1) (e.2, 0, false) =
        (if e.1 = i then 1 else 0) + (if e.2 = i then 1 else 0) := by
      intro ⟨a, b⟩
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [prismTail, crossing, ha, hb]
    simp only [hblk, list_sum_map_add, sum_arcs_fst_ite ht i 1, sum_arcs_snd_ite ht i 1]
  · change ((arcs r l r).map (fun e =>
      crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = 1))
        (e.1, 0, false) (prismTail e.1) (e.2, 0, false))).sum = 2
    have hblk : ∀ e : I × I,
        crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = 1))
          (e.1, 0, false) (prismTail e.1) (e.2, 0, false) =
        if e.1 = i then 2 else 0 := by
      intro ⟨a, b⟩
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [prismTail, crossing, ha, hb]
    simp only [hblk, sum_arcs_fst_ite ht i 2]
  · change ((arcs r l r).map (fun e =>
      crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = 2))
        (e.1, 0, false) (prismTail e.1) (e.2, 0, false))).sum = 2
    have hblk : ∀ e : I × I,
        crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = 2))
          (e.1, 0, false) (prismTail e.1) (e.2, 0, false) =
        if e.1 = i then 2 else 0 := by
      intro ⟨a, b⟩
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [prismTail, crossing, ha, hb]
    simp only [hblk, sum_arcs_fst_ite ht i 2]

/-- The cut of columns 0 and 1 has `crossing` equal to 2 on the expanded tour. -/
theorem crossing_ab_expand [DecidableEq I] {r : I} {l : List I} (ht : IsTour r l) (i : I) :
    crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 ≠ 2))
      (r, 0, false) (expand r l) (r, 0, false) = 2 := by
  rw [crossing_expand]
  have hblk : ∀ e : I × I,
      crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 ≠ 2))
        (e.1, 0, false) (prismTail e.1) (e.2, 0, false) =
      (if e.1 = i then 1 else 0) + (if e.2 = i then 1 else 0) := by
    intro ⟨a, b⟩
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [prismTail, crossing, ha, hb]
  simp only [hblk, list_sum_map_add, sum_arcs_fst_ite ht i 1, sum_arcs_snd_ite ht i 1]

/-- The blue handle cut has `crossing` equal to 4 on the expanded tour. -/
theorem crossing_handle_expand [DecidableEq I] {r : I} {l : List I} (ht : IsTour r l) (i : I) :
    crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.2 = true))
      (r, 0, false) (expand r l) (r, 0, false) = 4 := by
  rw [crossing_expand]
  have hblk : ∀ e : I × I,
      crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.2 = true))
        (e.1, 0, false) (prismTail e.1) (e.2, 0, false) =
      if e.1 = i then 4 else 0 := by
    intro ⟨a, b⟩
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [prismTail, crossing, ha, hb]
  simp only [hblk, sum_arcs_fst_ite ht i 4]

/-- Each lifted block cut keeps its exact `crossing` count on the expanded tour. -/
theorem crossing_lifted_expand (s : I → Bool) (r : I) (l : List I) :
    crossing (fun v : I × (Fin 3 × Bool) => s v.1)
      (r, 0, false) (expand r l) (r, 0, false) = crossing s r l r := by
  rw [crossing_expand, crossing_eq_sum_arcs]
  congr 1
  apply List.map_congr_left
  intro ⟨a, b⟩ _
  simp [prismTail, crossing]

end ExactCounts

section LocalCombBound

variable {I : Type*}

private theorem up_ge_one {V : Type*} (s : V → Bool) (a z : V) (l : List V)
    (ha : s a = false) (h : ∃ b ∈ l, s b = true) : 1 ≤ up s a l z := by
  induction l generalizing a with
  | nil => simp at h
  | cons b l ih =>
    cases hb : s b
    · obtain ⟨v, hv, hvt⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp [hb] at hvt
      · simpa [up, ha, hb] using ih b hb ⟨v, hv', hvt⟩
    · simp [up, ha, hb]

private theorem crossing_ge_two {V : Type*} (s : V → Bool) {r : V} {l : List V} (ht : IsTour r l)
    (hf : ∃ u, s u = false) (htr : ∃ v, s v = true) :
    2 ≤ crossing s r l r := by
  cases hr : s r
  · obtain ⟨v, hv⟩ := htr
    have hvne : v ≠ r := by
      intro h; subst h; simp [hr] at hv
    have hu := up_ge_one s r r l hr ⟨v, (ht.2.2 v).resolve_left hvne, hv⟩
    have hc := closed_crossing s r l
    omega
  · rw [← crossing_compl s r r l]
    obtain ⟨u, hu⟩ := hf
    have hune : u ≠ r := by
      intro h; subst h; simp [hr] at hu
    have hrc : sᶜ r = false := by simp [Bool.compl_eq_bnot, hr]
    have huc : sᶜ u = true := by simp [Bool.compl_eq_bnot, hu]
    have hu1 := up_ge_one sᶜ r r l hrc ⟨u, (ht.2.2 u).resolve_left hune, huc⟩
    have hc := closed_crossing sᶜ r l
    omega

/-- Each pair tooth cut has a minimum `crossing` of 2 on each Hamiltonian tour. -/
theorem tooth_crossing_ge_two [DecidableEq I] {r : I × (Fin 3 × Bool)}
    {l : List (I × (Fin 3 × Bool))} (ht : IsTour r l) (i : I) (j : Fin 3) :
    2 ≤ crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = j)) r l r := by
  refine crossing_ge_two _ ht ⟨(i, j + 1, false), ?_⟩ ⟨(i, j, false), by simp⟩
  fin_cases j <;> simp

private theorem arc_ne_aux {V : Type*} {a z : V} {m : List V}
    (hnd : (a :: m).Nodup) (hz : z ∉ m) (hne : m = [] → a ≠ z) :
    ∀ e ∈ arcs a m z, e.1 ≠ e.2 := by
  induction m generalizing a with
  | nil =>
    intro e he
    simp only [arcs_nil, List.mem_singleton] at he
    subst he
    exact hne rfl
  | cons b m ih =>
    intro e he
    rw [arcs_cons, List.mem_cons] at he
    rw [List.nodup_cons] at hnd
    rcases he with rfl | he'
    · intro h
      dsimp only at h
      exact hnd.1 (h ▸ List.mem_cons_self)
    · have hzb : z ≠ b := fun h => hz (h ▸ List.mem_cons_self)
      have hzm : z ∉ m := fun h => hz (List.mem_cons_of_mem b h)
      exact ih hnd.2 hzm (fun _ => hzb.symm) e he'

private theorem arc_ne_of_isTour {V : Type*} {r : V} {l : List V} (ht : IsTour r l)
    (hnt : ∃ w : V, w ≠ r) : ∀ e ∈ arcs r l r, e.1 ≠ e.2 := by
  have hlne : l ≠ [] := by
    intro hl
    subst hl
    obtain ⟨w, hw⟩ := hnt
    rcases ht.2.2 w with h | h
    · exact hw h
    · cases h
  exact arc_ne_aux (List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩) ht.2.1 (fun h => absurd h hlne)

private theorem arc_local_ineq [DecidableEq I] (i : I) {u v : I × (Fin 3 × Bool)} (huv : u ≠ v) :
    (if u.1 = i then 1 else 0) + (if v.1 = i then 1 else 0) ≤
      (∑ j : Fin 3,
        if decide (u.1 = i ∧ u.2.1 = j) != decide (v.1 = i ∧ v.2.1 = j) then 1 else 0) +
      2 * (if decide (u.1 = i ∧ u.2.2 = true) != decide (v.1 = i ∧ v.2.2 = true)
        then 1 else 0) := by
  rw [Fin.sum_univ_three]
  rcases u with ⟨ui, uj, ub⟩
  rcases v with ⟨vi, vj, vb⟩
  by_cases hui : ui = i <;> by_cases hvi : vi = i
  · subst hui; subst hvi
    fin_cases uj <;> fin_cases vj <;> cases ub <;> cases vb <;> simp_all
  · subst hui
    fin_cases uj <;> cases ub <;> simp_all
  · subst hvi
    fin_cases vj <;> cases vb <;> simp_all
  · simp [hui, hvi]

private theorem list_sum_map_le {α : Type*} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem list_sum_map_mul_left {α : Type*} (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_ite_eq_filter_length {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.map (fun x => if p x = true then 1 else 0)).sum = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih, Nat.add_comm]

private theorem sum_inBlock_tour [DecidableEq I] {r : I × (Fin 3 × Bool)}
    {l : List (I × (Fin 3 × Bool))} (ht : IsTour r l) (i : I) :
    ((r :: l).map (fun v => if v.1 = i then 1 else 0)).sum = 6 := by
  have hite : (r :: l).map (fun v => if v.1 = i then 1 else 0) =
      (r :: l).map (fun v => if decide (v.1 = i) = true then 1 else 0) := by
    apply List.map_congr_left
    intro v _
    simp
  rw [hite, sum_ite_eq_filter_length]
  have hperm : ((r :: l).filter (fun v => decide (v.1 = i))).Perm (prismBlock i) := by
    rw [List.perm_ext_iff_of_nodup
      ((List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩).filter _) (prismBlock_nodup i)]
    intro v
    simp only [List.mem_filter, decide_eq_true_eq, mem_prismBlock_iff]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_cons.mpr (ht.2.2 v), h⟩⟩
  rw [hperm.length_eq]
  rfl

/-- For each Hamiltonian tour and prism `i`, the tooth `crossing` sum plus 2 times the blue handle
`crossing` is 12 or more. -/
theorem local_twelve_bound [DecidableEq I] {r : I × (Fin 3 × Bool)}
    {l : List (I × (Fin 3 × Bool))} (ht : IsTour r l) (i : I) :
    12 ≤
      (∑ j : Fin 3,
        crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = j)) r l r) +
      2 * crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.2 = true)) r l r := by
  have hnt : ∃ w : I × (Fin 3 × Bool), w ≠ r :=
    ⟨(r.1, r.2.1, !r.2.2), fun h => by
      have h2 := congrArg (fun v => v.2.2) h
      cases hb : r.2.2 <;> simp [hb] at h2⟩
  have hsum := list_sum_map_le (xs := arcs r l r)
    (f := fun e => (if e.1.1 = i then 1 else 0) + (if e.2.1 = i then 1 else 0))
    (g := fun e =>
      (∑ j : Fin 3,
        if decide (e.1.1 = i ∧ e.1.2.1 = j) != decide (e.2.1 = i ∧ e.2.2.1 = j)
          then 1 else 0) +
      2 * (if decide (e.1.1 = i ∧ e.1.2.2 = true) != decide (e.2.1 = i ∧ e.2.2.2 = true)
        then 1 else 0))
    (fun e he => arc_local_ineq i (arc_ne_of_isTour ht hnt e he))
  have hlhs :
      ((arcs r l r).map (fun e => (if e.1.1 = i then 1 else 0) + (if e.2.1 = i then 1 else 0))).sum =
        12 := by
    rw [list_sum_map_add]
    have h1 : ((arcs r l r).map (fun e => if e.1.1 = i then 1 else 0)).sum = 6 := by
      have hmap : (arcs r l r).map (fun e => if e.1.1 = i then 1 else 0) =
          ((arcs r l r).map Prod.fst).map (fun v => if v.1 = i then 1 else 0) := by
        rw [List.map_map]; rfl
      rw [hmap, show (arcs r l r).map Prod.fst = r :: l from List.map_fst_zip (by simp)]
      exact sum_inBlock_tour ht i
    have h2 : ((arcs r l r).map (fun e => if e.2.1 = i then 1 else 0)).sum = 6 := by
      have hmap : (arcs r l r).map (fun e => if e.2.1 = i then 1 else 0) =
          ((arcs r l r).map Prod.snd).map (fun v => if v.1 = i then 1 else 0) := by
        rw [List.map_map]; rfl
      rw [hmap, show (arcs r l r).map Prod.snd = l ++ [r] from List.map_snd_zip (by simp)]
      have hperm : (l ++ [r]).Perm (r :: l) := List.perm_append_comm
      rw [(hperm.map (fun v => if v.1 = i then 1 else 0)).sum_eq]
      exact sum_inBlock_tour ht i
    rw [h1, h2]
  have hrhs :
      ((arcs r l r).map (fun e =>
        (∑ j : Fin 3,
          if decide (e.1.1 = i ∧ e.1.2.1 = j) != decide (e.2.1 = i ∧ e.2.2.1 = j)
            then 1 else 0) +
        2 * (if decide (e.1.1 = i ∧ e.1.2.2 = true) != decide (e.2.1 = i ∧ e.2.2.2 = true)
          then 1 else 0))).sum =
      (∑ j : Fin 3,
        crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = j)) r l r) +
      2 * crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.2 = true)) r l r := by
    simp only [Fin.sum_univ_three, list_sum_map_add, list_sum_map_mul_left, crossing_eq_sum_arcs]
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- Local comb bound for each Hamiltonian tour. For each prism `i`, the blue handle `crossing`
plus the tooth `crossing` sum is 10 or more. -/
theorem local_comb_bound [DecidableEq I] {r : I × (Fin 3 × Bool)}
    {l : List (I × (Fin 3 × Bool))} (ht : IsTour r l) (i : I) :
    10 ≤
      crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.2 = true)) r l r +
      ∑ j : Fin 3,
        crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = j)) r l r := by
  have h12 := local_twelve_bound ht i
  have h0 := tooth_crossing_ge_two ht i 0
  have h1 := tooth_crossing_ge_two ht i 1
  have h2 := tooth_crossing_ge_two ht i 2
  have heven := closed_crossing
    (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.2 = true)) r l
  rw [Fin.sum_univ_three] at h12 ⊢
  omega

/-- The sum of the local inequalities has a lower bound of 12 for each prism. -/
theorem sum_twelve_bound [Fintype I] [DecidableEq I] {r : I × (Fin 3 × Bool)}
    {l : List (I × (Fin 3 × Bool))} (ht : IsTour r l) :
    12 * Fintype.card I ≤
      (∑ i : I, ∑ j : Fin 3,
        crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = j)) r l r) +
      2 * ∑ i : I,
        crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.2 = true)) r l r := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => local_twelve_bound ht i)
  simpa [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm] using h

/-- The sum of the comb bounds gives 10 for each prism. -/
theorem sum_comb_bound [Fintype I] [DecidableEq I] {r : I × (Fin 3 × Bool)}
    {l : List (I × (Fin 3 × Bool))} (ht : IsTour r l) :
    10 * Fintype.card I ≤
      ∑ i : I,
        (crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.2 = true)) r l r +
        ∑ j : Fin 3,
          crossing (fun v : I × (Fin 3 × Bool) => decide (v.1 = i ∧ v.2.1 = j)) r l r) := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => local_comb_bound ht i)
  simpa [Nat.mul_comm] using h

end LocalCombBound

#print axioms isTour_expand
#print axioms crossing_tooth_expand
#print axioms crossing_ab_expand
#print axioms crossing_handle_expand
#print axioms crossing_lifted_expand
#print axioms tooth_crossing_ge_two
#print axioms local_twelve_bound
#print axioms local_comb_bound
#print axioms sum_twelve_bound
#print axioms sum_comb_bound

end PrismTour
