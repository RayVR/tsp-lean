import TreeBalance
import SelectedCutTours

/-!
# Tree Order and Prism Expansion

Each finite nonempty type has a disjoint binary leaf tree that covers all elements.
Depth-first order gives a tour that crosses each proper subtree cut two times.
Each disjoint binary leaf tree has a maximum of `2 * Fintype.card I` subtrees.
The prism expansion replaces each leaf with a binary subtree on six vertices.
-/

namespace TreeBalance.BinTree

section CoveringTree

variable {I : Type*} [DecidableEq I]

/-- A binary tree from the first leaf and the remaining leaves. -/
def ofList (a : I) : List I → BinTree I
  | [] => .leaf a
  | b :: bs => .node (.leaf a) (ofList b bs)

lemma ofList_leaves (a : I) (l : List I) :
    (ofList a l).leaves = (a :: l).toFinset := by
  induction l generalizing a with
  | nil => simp [ofList, leaves]
  | cons b bs ih =>
    rw [ofList, leaves, leaves, ih]
    ext x
    simp
    tauto

lemma ofList_disjointSubtrees {a : I} {l : List I} (hnd : (a :: l).Nodup) :
    (ofList a l).DisjointSubtrees := by
  induction l generalizing a with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    refine ⟨?_, trivial, ih hnd'⟩
    rw [leaves, ofList_leaves]
    exact Finset.disjoint_singleton_left.mpr (by simpa using ha)

/-- Each finite nonempty type has a disjoint binary tree that covers all elements. -/
theorem exists_covering_tree (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∃ t : BinTree I, t.DisjointSubtrees ∧ t.leaves = Finset.univ := by
  let L : List I := (Finset.univ : Finset I).toList
  have hnd : L.Nodup := Finset.nodup_toList _
  have hne : L ≠ [] := by
    intro h
    have ⟨v⟩ := ‹Nonempty I›
    have hv : v ∈ L := Finset.mem_toList.mpr (Finset.mem_univ v)
    simp [h] at hv
  cases hL : L with
  | nil => exact absurd hL hne
  | cons a l =>
    rw [hL] at hnd
    refine ⟨ofList a l, ofList_disjointSubtrees hnd, ?_⟩
    rw [ofList_leaves, ← hL, Finset.toList_toFinset]

end CoveringTree

section SubtreeCard

variable {I : Type*} [DecidableEq I]

lemma nonempty_of_mem_subtrees {t : BinTree I} {P : Finset I}
    (hP : P ∈ t.subtrees) : P.Nonempty := by
  induction t with
  | leaf v =>
    rw [subtrees, Finset.mem_singleton] at hP
    exact hP.symm ▸ Finset.singleton_nonempty v
  | node l r ihl ihr =>
    rw [subtrees, Finset.mem_insert, Finset.mem_union] at hP
    rcases hP with rfl|hl|hr
    · exact l.leaves_nonempty.mono Finset.subset_union_left
    · exact ihl hl
    · exact ihr hr

lemma parent_not_in_children {l r : BinTree I} (hd : Disjoint l.leaves r.leaves) :
    l.leaves ∪ r.leaves ∉ l.subtrees ∪ r.subtrees := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨v,hv⟩ := r.leaves_nonempty
    exact Finset.disjoint_left.mp hd
      (subset_leaves_of_mem_subtrees h (Finset.mem_union_right _ hv)) hv
  · obtain ⟨v,hv⟩ := l.leaves_nonempty
    exact Finset.disjoint_left.mp hd hv
      (subset_leaves_of_mem_subtrees h (Finset.mem_union_left _ hv))

/-- A binary tree with distinct leaves has `2 * t.leaves.card - 1` subtrees. -/
theorem subtrees_card (t : BinTree I) (ht : t.DisjointSubtrees) :
    t.subtrees.card + 1 = 2 * t.leaves.card := by
  induction t with
  | leaf v => simp [subtrees, leaves]
  | node l r ihl ihr =>
    rcases ht with ⟨hdisj, hl, hr⟩
    have hl' := ihl hl
    have hr' := ihr hr
    have hcard : (l.leaves ∪ r.leaves).card = l.leaves.card + r.leaves.card :=
      Finset.card_union_of_disjoint hdisj
    have hsub : Disjoint l.subtrees r.subtrees := by
      refine Finset.disjoint_left.mpr fun P hp hq => ?_
      obtain ⟨v,hv⟩ := nonempty_of_mem_subtrees hp
      exact Finset.disjoint_left.mp hdisj
        (subset_leaves_of_mem_subtrees hp hv) (subset_leaves_of_mem_subtrees hq hv)
    rw [subtrees, leaves, Finset.card_insert_of_not_mem (parent_not_in_children hdisj),
      Finset.card_union_of_disjoint hsub, hcard]
    omega

/-- A disjoint binary tree has a maximum of `2 * Fintype.card I` subtrees. -/
theorem subtrees_card_le [Fintype I] (t : BinTree I) (ht : t.DisjointSubtrees) :
    t.subtrees.card ≤ 2 * Fintype.card I := by
  have h1 := subtrees_card t ht
  have h2 : t.leaves.card ≤ Fintype.card I := Finset.card_le_univ t.leaves
  omega

end SubtreeCard

section DFSTour

variable {I : Type*}

/-- The leaves of a binary tree in depth-first order. -/
def toList : BinTree I → List I
  | .leaf v => [v]
  | .node l r => l.toList ++ r.toList

lemma toList_ne_nil (t : BinTree I) : t.toList ≠ [] := by
  induction t with
  | leaf _ => simp [toList]
  | node l _ ihl _ => simp [toList, ihl]

lemma mem_toList [DecidableEq I] (t : BinTree I) (v : I) :
    v ∈ t.toList ↔ v ∈ t.leaves := by
  induction t with
  | leaf w => simp [toList, leaves]
  | node l r ihl ihr => simp [toList, leaves, ihl, ihr]

lemma toList_nodup [DecidableEq I] {t : BinTree I} (ht : t.DisjointSubtrees) :
    t.toList.Nodup := by
  induction t with
  | leaf _ => simp [toList]
  | node l r ihl ihr =>
    rcases ht with ⟨hdisj, hl, hr⟩
    rw [toList, List.nodup_append]
    refine ⟨ihl hl, ihr hr, fun x hxl hxr => ?_⟩
    exact Finset.disjoint_left.mp hdisj ((mem_toList l x).mp hxl) ((mem_toList r x).mp hxr)

/-- The leaves of each subtree give one nonempty interval in depth-first order. -/
theorem exists_interval_of_mem_subtrees [DecidableEq I] {t : BinTree I} {P : Finset I}
    (hP : P ∈ t.subtrees) :
    ∃ pre mid post : List I,
      t.toList = pre ++ mid ++ post ∧ mid ≠ [] ∧ ∀ v, v ∈ mid ↔ v ∈ P := by
  induction t with
  | leaf w =>
    simp only [subtrees, Finset.mem_singleton] at hP
    subst hP
    exact ⟨[], [w], [], by simp [toList], by simp, by simp⟩
  | node l r ihl ihr =>
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at hP
    rcases hP with rfl | hPl | hPr
    · refine ⟨[], (BinTree.node l r).toList, [], by simp, toList_ne_nil _, fun v => ?_⟩
      exact mem_toList (.node l r) v
    · obtain ⟨pre, mid, post, heq, hne, hmem⟩ := ihl hPl
      refine ⟨pre, mid, post ++ r.toList, ?_, hne, hmem⟩
      simp [toList, heq, List.append_assoc]
    · obtain ⟨pre, mid, post, heq, hne, hmem⟩ := ihr hPr
      refine ⟨l.toList ++ pre, mid, post, ?_, hne, hmem⟩
      simp [toList, heq, List.append_assoc]

private lemma up_all_true (s : I → Bool) {a z : I} {l : List I}
    (h : ∀ x ∈ a :: l, s x = true) :
    SelectedCutTours.up s a l z = 0 := by
  induction l generalizing a with
  | nil =>
    have ha : s a = true := h a (by simp)
    simp [SelectedCutTours.up, ha]
  | cons b l ih =>
    have ha : s a = true := h a (by simp)
    have hbl : ∀ x ∈ b :: l, s x = true := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp [SelectedCutTours.up, ha, ih hbl]

private lemma up_all_false (s : I → Bool) {a z : I} {l : List I}
    (h : ∀ x ∈ a :: l, s x = false) :
    SelectedCutTours.up s a l z = if s z then 1 else 0 := by
  induction l generalizing a with
  | nil =>
    have ha : s a = false := h a (by simp)
    simp [SelectedCutTours.up, ha]
  | cons b l ih =>
    have ha : s a = false := h a (by simp)
    have hb : s b = false := h b (by simp)
    have hbl : ∀ x ∈ b :: l, s x = false := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp [SelectedCutTours.up, ha, hb, ih hbl]

private lemma up_append (s : I → Bool) (a b z : I) (p q : List I) :
    SelectedCutTours.up s a (p ++ b :: q) z =
      SelectedCutTours.up s a p b + SelectedCutTours.up s b q z := by
  induction p generalizing a with
  | nil => simp [SelectedCutTours.up]
  | cons x p ih => simp [SelectedCutTours.up, ih, Nat.add_assoc]

private lemma up_of_interval (s : I → Bool) {r : I} {l pre mid post : List I}
    (heq : r :: l = pre ++ mid ++ post)
    (hmid_ne : mid ≠ []) (hout_ne : pre ≠ [] ∨ post ≠ [])
    (hmid : ∀ x ∈ mid, s x = true)
    (hpre : ∀ x ∈ pre, s x = false)
    (hpost : ∀ x ∈ post, s x = false) :
    SelectedCutTours.up s r l r = 1 := by
  cases pre with
  | nil =>
    cases mid with
    | nil => exact absurd rfl hmid_ne
    | cons m₀ m =>
      cases post with
      | nil => simp at hout_ne
      | cons q₀ q =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rw [up_append, up_all_true s hmid, up_all_false s hpost, hmid r (by simp)]
        simp
  | cons p₀ p =>
    cases mid with
    | nil => exact absurd rfl hmid_ne
    | cons m₀ m =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rw [List.append_assoc, List.cons_append, up_append, up_all_false s hpre, hmid m₀ (by simp)]
      cases post with
      | nil =>
        rw [List.append_nil, up_all_true s hmid]
        simp
      | cons q₀ q =>
        rw [up_append, up_all_true s hmid, up_all_false s hpost, hpre r (by simp)]
        simp

/-- Depth-first order gives a tour that crosses each proper subtree cut two times. -/
theorem exists_tour_crossing_two [Fintype I] [DecidableEq I]
    (t : BinTree I) (ht : t.DisjointSubtrees) (hcov : t.leaves = Finset.univ) :
    ∃ r l, TSPRealTours.IsTour r l ∧
      ∀ P ∈ t.subtrees, P ≠ Finset.univ →
        SelectedCutTours.crossing (fun v => decide (v ∈ P)) r l r = 2 := by
  have hne : t.toList ≠ [] := toList_ne_nil t
  have hnd : t.toList.Nodup := toList_nodup ht
  cases hL : t.toList with
  | nil => exact absurd hL hne
  | cons r l =>
    rw [hL] at hnd
    obtain ⟨hrl, hlnd⟩ := List.nodup_cons.mp hnd
    refine ⟨r, l, ⟨hlnd, hrl, fun v => ?_⟩, ?_⟩
    · have hv : v ∈ t.toList := (mem_toList t v).mpr (by rw [hcov]; exact Finset.mem_univ v)
      rw [hL] at hv
      exact List.mem_cons.mp hv
    · intro P hP hPun
      obtain ⟨pre, mid, post, hsplit, hmid_ne, hmid_mem⟩ := exists_interval_of_mem_subtrees hP
      have hsplit' : r :: l = pre ++ mid ++ post := hL ▸ hsplit
      have hnd_split : (pre ++ mid ++ post).Nodup := hsplit' ▸ hnd
      have hnd_pm : (pre ++ mid).Nodup := (List.nodup_append.mp hnd_split).1
      have hdisj_pre_mid : ∀ x ∈ pre, x ∉ mid := (List.nodup_append.mp hnd_pm).2.2
      have hdisj_pm_post : ∀ x ∈ pre ++ mid, x ∉ post := (List.nodup_append.mp hnd_split).2.2
      have hmid_true : ∀ x ∈ mid, decide (x ∈ P) = true := fun x hx =>
        decide_eq_true ((hmid_mem x).mp hx)
      have hpre_false : ∀ x ∈ pre, decide (x ∈ P) = false := fun x hx =>
        decide_eq_false (fun hxP => hdisj_pre_mid x hx ((hmid_mem x).mpr hxP))
      have hpost_false : ∀ x ∈ post, decide (x ∈ P) = false := fun x hx =>
        decide_eq_false (fun hxP =>
          hdisj_pm_post x (List.mem_append_right pre ((hmid_mem x).mpr hxP)) hx)
      have hout_ne : pre ≠ [] ∨ post ≠ [] := by
        by_contra hboth
        push_neg at hboth
        rcases hboth with ⟨rfl, rfl⟩
        apply hPun
        ext v
        simp only [Finset.mem_univ, iff_true]
        have hv : v ∈ t.toList := (mem_toList t v).mpr (by rw [hcov]; exact Finset.mem_univ v)
        rw [hsplit] at hv
        simp only [List.nil_append, List.append_nil] at hv
        exact (hmid_mem v).mp hv
      rw [SelectedCutTours.closed_crossing]
      have hup := up_of_interval (fun v => decide (v ∈ P)) hsplit' hmid_ne hout_ne
        hmid_true hpre_false hpost_false
      omega

end DFSTour

section PrismExpansion

variable {I : Type*}

/-- The two leaves for block `i` and column `j`. -/
def prismCherry (i : I) (j : Fin 3) : BinTree (I × (Fin 3 × Bool)) :=
  .node (.leaf (i, j, false)) (.leaf (i, j, true))

/-- The six-leaf binary subtree for block `i`. -/
def prismBlock (i : I) : BinTree (I × (Fin 3 × Bool)) :=
  .node (.node (prismCherry i 0) (prismCherry i 1)) (prismCherry i 2)

/-- Replace each leaf of a binary tree with its six-leaf prism subtree. -/
def prismExpand : BinTree I → BinTree (I × (Fin 3 × Bool))
  | .leaf i => prismBlock i
  | .node l r => .node (prismExpand l) (prismExpand r)

private lemma prismCherry_disjointSubtrees [DecidableEq I] (i : I) (j : Fin 3) :
    (prismCherry i j).DisjointSubtrees := by
  simp [prismCherry, DisjointSubtrees, leaves]

variable [Fintype I] [DecidableEq I]

private lemma prismCherry_leaves (i : I) (j : Fin 3) :
    (prismCherry i j).leaves =
      Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i ∧ v.2.1 = j) := by
  ext ⟨a, k, b⟩
  cases b <;> simp [prismCherry, leaves, Prod.ext_iff]

private lemma prismDouble_leaves (i : I) :
    (BinTree.node (prismCherry i 0) (prismCherry i 1)).leaves =
      Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i ∧ v.2.1 ≠ 2) := by
  ext ⟨a, k, b⟩
  fin_cases k <;> simp [leaves, prismCherry_leaves]

private lemma prismBlock_leaves (i : I) :
    (prismBlock i).leaves =
      Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i) := by
  ext ⟨a, k, b⟩
  fin_cases k <;> simp [prismBlock, leaves, prismDouble_leaves, prismCherry_leaves]

private lemma prismBlock_disjointSubtrees (i : I) :
    (prismBlock i).DisjointSubtrees := by
  refine ⟨?_, ⟨?_, prismCherry_disjointSubtrees i 0, prismCherry_disjointSubtrees i 1⟩,
    prismCherry_disjointSubtrees i 2⟩
  · rw [prismDouble_leaves, prismCherry_leaves, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hv1.2 hv2.2
  · rw [prismCherry_leaves, prismCherry_leaves, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact absurd (hv1.2.symm.trans hv2.2) (by decide)

private lemma mem_prismBlock_subtrees (i : I) (S : Finset (I × (Fin 3 × Bool))) :
    S ∈ (prismBlock i).subtrees ↔
      (∃ v : I × (Fin 3 × Bool), v.1 = i ∧ S = {v}) ∨
      (∃ j : Fin 3,
        S = Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i ∧ v.2.1 = j)) ∨
      S = Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i ∧ v.2.1 ≠ 2) ∨
      S = Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i) := by
  have hroot : (prismBlock i).leaves =
      Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i) := prismBlock_leaves i
  have hdbl : (BinTree.node (prismCherry i 0) (prismCherry i 1)).leaves =
      Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i ∧ v.2.1 ≠ 2) := prismDouble_leaves i
  have hc0 := prismCherry_leaves i 0
  have hc1 := prismCherry_leaves i 1
  have hc2 := prismCherry_leaves i 2
  change S ∈ insert (prismBlock i).leaves
    (insert (BinTree.node (prismCherry i 0) (prismCherry i 1)).leaves
      ((prismCherry i 0).subtrees ∪ (prismCherry i 1).subtrees) ∪
      (prismCherry i 2).subtrees) ↔ _
  rw [hroot, hdbl]
  simp only [prismCherry, subtrees, leaves] at hc0 hc1 hc2 ⊢
  rw [hc0, hc1, hc2]
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro (rfl | ((rfl | ((rfl | rfl | rfl) | (rfl | rfl | rfl))) | (rfl | rfl | rfl)))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · exact Or.inl ⟨(i, 0, false), rfl, rfl⟩
    · exact Or.inl ⟨(i, 0, true), rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨1, rfl⟩)
    · exact Or.inl ⟨(i, 1, false), rfl, rfl⟩
    · exact Or.inl ⟨(i, 1, true), rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨2, rfl⟩)
    · exact Or.inl ⟨(i, 2, false), rfl, rfl⟩
    · exact Or.inl ⟨(i, 2, true), rfl, rfl⟩
  · rintro (⟨⟨a, k, b⟩, rfl, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl)
    · fin_cases k <;> cases b <;> simp
    · fin_cases j <;> simp
    · exact Or.inr (Or.inl (Or.inl rfl))
    · exact Or.inl rfl

/-- The leaves of the expanded tree lift the leaves of the base tree. -/
theorem prismExpand_leaves (t : BinTree I) :
    (prismExpand t).leaves =
      Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 ∈ t.leaves) := by
  induction t with
  | leaf i =>
    simpa [prismExpand, leaves] using prismBlock_leaves i
  | node l r ihl ihr =>
    ext v
    simp [prismExpand, leaves, ihl, ihr]

/-- The expanded tree covers all vertices of the prism ground set. -/
theorem prismExpand_leaves_univ {t : BinTree I} (hcov : t.leaves = Finset.univ) :
    (prismExpand t).leaves = Finset.univ := by
  simp [prismExpand_leaves, hcov]

/-- The expanded tree has disjoint subtrees. -/
theorem prismExpand_disjointSubtrees {t : BinTree I} (ht : t.DisjointSubtrees) :
    (prismExpand t).DisjointSubtrees := by
  induction t with
  | leaf i => exact prismBlock_disjointSubtrees i
  | node l r ihl ihr =>
    rcases ht with ⟨hdisj, hl, hr⟩
    refine ⟨?_, ihl hl, ihr hr⟩
    rw [prismExpand_leaves, prismExpand_leaves, Finset.disjoint_left]
    intro v hvl hvr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvl hvr
    exact Finset.disjoint_left.mp hdisj hvl hvr

private lemma mem_prismExpand_subtrees_aux (t : BinTree I) (S : Finset (I × (Fin 3 × Bool))) :
    S ∈ (prismExpand t).subtrees ↔
      (∃ v : I × (Fin 3 × Bool), v.1 ∈ t.leaves ∧ S = {v}) ∨
      (∃ i ∈ t.leaves, ∃ j : Fin 3,
        S = Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i ∧ v.2.1 = j)) ∨
      (∃ i ∈ t.leaves,
        S = Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i ∧ v.2.1 ≠ 2)) ∨
      (∃ P ∈ t.subtrees,
        S = Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 ∈ P)) := by
  induction t with
  | leaf i =>
    rw [prismExpand, mem_prismBlock_subtrees]
    simp only [leaves, subtrees, Finset.mem_singleton]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr (Or.inl ⟨i, rfl, j, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨{i}, rfl, by ext v; simp⟩))
    · rintro (⟨v, hv, rfl⟩ | ⟨i', rfl, j, rfl⟩ | ⟨i', rfl, rfl⟩ | ⟨P, rfl, rfl⟩)
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (by ext v; simp)))
  | node l r ihl ihr =>
    have hroot : (prismExpand l).leaves ∪ (prismExpand r).leaves =
        Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 ∈ l.leaves ∪ r.leaves) := by
      simpa [prismExpand, leaves] using prismExpand_leaves (.node l r)
    simp only [prismExpand, subtrees, Finset.mem_insert, Finset.mem_union, leaves, hroot, ihl, ihr]
    constructor
    · rintro (rfl | (h | h))
      · exact Or.inr (Or.inr (Or.inr ⟨l.leaves ∪ r.leaves, Or.inl rfl, by ext v; simp⟩))
      · rcases h with ⟨v, hv, rfl⟩ | ⟨i, hi, j, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨P, hP, rfl⟩
        · exact Or.inl ⟨v, Or.inl hv, rfl⟩
        · exact Or.inr (Or.inl ⟨i, Or.inl hi, j, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨i, Or.inl hi, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨P, Or.inr (Or.inl hP), rfl⟩))
      · rcases h with ⟨v, hv, rfl⟩ | ⟨i, hi, j, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨P, hP, rfl⟩
        · exact Or.inl ⟨v, Or.inr hv, rfl⟩
        · exact Or.inr (Or.inl ⟨i, Or.inr hi, j, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨i, Or.inr hi, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨P, Or.inr (Or.inr hP), rfl⟩))
    · rintro (⟨v, hv | hv, rfl⟩ | ⟨i, hi | hi, j, rfl⟩ | ⟨i, hi | hi, rfl⟩ |
        ⟨P, rfl | hP | hP, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨v, hv, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨i, hi, j, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, j, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
      · exact Or.inl (by ext v; simp)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨P, hP, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨P, hP, rfl⟩))))

/-- Give the exact set of subtrees of the expanded prism tree. -/
theorem mem_prismExpand_subtrees {t : BinTree I} (hcov : t.leaves = Finset.univ)
    (S : Finset (I × (Fin 3 × Bool))) :
    S ∈ (prismExpand t).subtrees ↔
      (∃ v : I × (Fin 3 × Bool), S = {v}) ∨
      (∃ (i : I) (j : Fin 3),
        S = Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i ∧ v.2.1 = j)) ∨
      (∃ i : I,
        S = Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 = i ∧ v.2.1 ≠ 2)) ∨
      (∃ P ∈ t.subtrees,
        S = Finset.univ.filter (fun v : I × (Fin 3 × Bool) => v.1 ∈ P)) := by
  simpa [hcov] using mem_prismExpand_subtrees_aux t S

end PrismExpansion

#print axioms exists_covering_tree
#print axioms subtrees_card
#print axioms subtrees_card_le
#print axioms exists_interval_of_mem_subtrees
#print axioms exists_tour_crossing_two
#print axioms prismExpand_leaves
#print axioms prismExpand_leaves_univ
#print axioms prismExpand_disjointSubtrees
#print axioms mem_prismExpand_subtrees

end TreeBalance.BinTree
