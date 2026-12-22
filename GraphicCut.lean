import GraphicRankLimit
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The largest cut score on the bipartite incidence example

Give the two hubs the same color.
A tree on the terminals of this color uses one middle vertex for each edge of a star.
The two hubs connect the remaining terminals.
-/

namespace GraphicRankLimit
open Finset

variable {s : ℕ}

/-- Each induced graph on k ≥ 3 vertices has at most 2k − 4 edges. -/
theorem sparsity (S : Finset (Vertex s)) (hs : 3 ≤ S.card) :
    (univ.filter fun e : Edge s ↦ (ends e).1 ∈ S ∧ (ends e).2 ∈ S).card + 4 ≤ 2 * S.card := by
  let A := univ.filter fun i : Fin s ↦ (.inl i : Vertex s) ∈ S
  let B := univ.filter fun j : Fin 2 ↦ (.inr (.inl j) : Vertex s) ∈ S
  let C := univ.filter fun p : Middle s ↦ (.inr (.inr p) : Vertex s) ∈ S
  have hsplit : S.card = A.card + (B.card + C.card) := by
    calc
      S.card = ∑ v : Vertex s, if v ∈ S then 1 else 0 := by
        rw [← card_filter]
        simp
      _ = _ := by simp only [A, B, C, card_filter, Fintype.sum_sum_type]
  let f := fun p : Middle s ↦
      ∑ b : Bool, if (ends (.inr (p,b))).1 ∈ S ∧ (ends (.inr (p,b))).2 ∈ S then 1 else 0
  have hcount :
      (univ.filter fun e : Edge s ↦ (ends e).1 ∈ S ∧ (ends e).2 ∈ S).card =
        B.card * A.card + ∑ p ∈ C, f p := by
    rw [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · simp only [B, A, card_filter, sum_mul, ite_mul, one_mul, zero_mul, ends, ite_and]
      apply sum_congr rfl
      intro j _
      by_cases hj : (.inr (.inl j) : Vertex s) ∈ S <;> simp [hj]
    · rw [sum_subset (subset_univ C)]
      · intro p _ hp
        simp only [C, mem_filter, mem_univ, true_and] at hp
        simp only [f, Fintype.sum_bool, ends, hp, false_and, if_false, zero_add]
  rw [hcount]
  have hb : B.card ≤ 2 := by simpa using card_le_univ B
  have hbound : ∑ p ∈ C, f p ≤ C.card * min 2 A.card := by
    calc
      _ ≤ ∑ _p ∈ C, min 2 A.card := by
        apply sum_le_sum
        intro p hpc
        have hp : (.inr (.inr p) : Vertex s) ∈ S := (mem_filter.mp hpc).2
        have mem1 : (.inl p.1.1 : Vertex s) ∈ S ↔ p.1.1 ∈ A := by simp [A]
        have mem2 : (.inl p.1.2 : Vertex s) ∈ S ↔ p.1.2 ∈ A := by simp [A]
        have hh : ({p.1.1,p.1.2} ∩ A : Finset (Fin s)).card =
            (if p.1.1 ∈ A then 1 else 0) + (if p.1.2 ∈ A then 1 else 0) := by
          rw [← filter_mem_eq_inter, card_filter, sum_insert (by simpa using p.2), sum_singleton]
        have hle := card_le_card (show ({p.1.1,p.1.2} ∩ A : Finset (Fin s)) ⊆ A
          from inter_subset_right)
        rw [hh] at hle
        simp only [f, Fintype.sum_bool, ends, hp, true_and, mem1, mem2]
        rw [add_comm]
        exact le_min (by split_ifs <;> decide) hle
      _ = _ := by simp
  by_cases ha : 2 ≤ A.card
  · rw [min_eq_left ha] at hbound
    interval_cases h : B.card <;> omega
  · have : A.card ≤ 1 := by omega
    rw [min_eq_right (by omega)] at hbound
    interval_cases h : A.card <;> simp only [mul_zero, mul_one] at hbound ⊢ <;> omega

private theorem by_height (F : Finset (Edge s)) (h : Vertex s → ℕ) (f : Edge s → Vertex s)
    (step : ∀ e ∈ F, (f e = (ends e).1 ∧ h (ends e).2 < h (ends e).1) ∨
                     (f e = (ends e).2 ∧ h (ends e).1 < h (ends e).2))
    (inj : Set.InjOn f ↑F) : IsForest F := by
  intro S hs
  obtain ⟨v, hv, hm⟩ := S.exists_min_image h hs
  apply lt_of_le_of_lt _ (card_erase_lt_of_mem hv)
  apply card_le_card_of_injOn f
  · intro e he
    obtain ⟨he, hu, hw⟩ := mem_filter.mp he
    rcases step e he with ⟨hf, hlt⟩ | ⟨hf, hlt⟩
    · rw [hf]
      exact mem_erase.mpr ⟨fun heq ↦ not_lt_of_ge (hm _ hw) (heq ▸ hlt), hu⟩
    · rw [hf]
      exact mem_erase.mpr ⟨fun heq ↦ not_lt_of_ge (hm _ hu) (heq ▸ hlt), hw⟩
  · exact inj.mono (show _ ⊆ (↑F : Set (Edge s)) from fun _ he ↦ (mem_filter.mp he).1)

variable (A : Finset (Fin s)) (r q : Fin s)

private def side : Vertex s → Bool
  | .inl i => decide (i ∈ A)
  | .inr (.inl _) => true
  | .inr (.inr p) => decide (p.1.1 ∈ A ∧ p.1.1 ≠ r)

private def keep : Edge s → Prop
  | .inl (h, i) => i ∉ A ∧ (h = 0 ∨ i = q)
  | .inr (p, false) => p.1.1 = r
  | .inr (p, true) => (p.1.1 ∈ A ∧ p.1.1 ≠ r) ≠ (p.1.2 ∈ A)

private def endpoint : Edge s → Vertex s
  | .inl (h, i) => if h = 0 then .inl i else .inr (.inl h)
  | .inr (p, false) => .inr (.inr p)
  | .inr (p, true) => if p.1.1 = r then .inl p.1.2 else .inr (.inr p)

private def level : Vertex s → ℕ
  | .inl i => if i = r then 0 else if i ∈ A then 2 else 1
  | .inr (.inl h) => if h = 0 then 0 else 2
  | .inr (.inr p) => if p.1.1 = r then 1 else 3

private theorem keep_forest (hr : r ∈ A) (F : Finset (Edge s))
    (hF : ∀ e ∈ F, keep A r q e) : IsForest F := by
  apply by_height F (level A r) (endpoint r)
  · intro e he
    have hk := hF e he
    rcases e with ⟨h, i⟩ | ⟨p, b⟩
    · simp only [keep] at hk
      have hir : i ≠ r := fun h ↦ hk.1 (h ▸ hr)
      by_cases hh : h = 0 <;> simp [endpoint, ends, level, hh, hir, hk.1]
    · cases b
      · simp only [keep] at hk
        simp [endpoint, ends, level, hk]
      · by_cases hp : p.1.1 = r
        · have hrp : p.1.2 ≠ r := by rw [← hp]; exact Ne.symm p.2
          have hpa : p.1.2 ∈ A := by simpa [keep, hp] using hk
          simp [endpoint, ends, level, hp, hrp, hpa]
        · simp only [ends, endpoint, level, if_neg hp]
          split_ifs <;> simp
  · let rev : Vertex s → Option (Edge s)
      | .inl i => if h : r = i then none else
          if i ∈ A then some (.inr (⟨(r,i), h⟩, true)) else some (.inl (0,i))
      | .inr (.inl h) => some (.inl (h,q))
      | .inr (.inr p) => some (.inr (p,decide (p.1.1 ≠ r)))
    have restore (e : Edge s) (he : e ∈ F) : rev (endpoint r e) = some e := by
      have hk := hF e he
      rcases e with ⟨h,i⟩ | ⟨p,b⟩
      · simp only [keep] at hk
        by_cases hh : h = 0
        · have hi : r ≠ i := fun h ↦ hk.1 (h ▸ hr)
          simp [rev, endpoint, hi, hh, hk.1]
        · simp [rev, endpoint, hh, hk.2.resolve_left hh]
      · cases b
        · simp only [keep] at hk
          simp [rev, endpoint, hk]
        · by_cases hp : p.1.1 = r
          · have hrp : r ≠ p.1.2 := by rw [← hp]; exact p.2
            have hpa : p.1.2 ∈ A := by simpa [keep, hp] using hk
            simp [rev, endpoint, hp, hrp, hpa, Subtype.ext (show
              (⟨(r,p.1.2),hrp⟩ : Middle s).val = p.val from Prod.ext hp.symm rfl)]
          · simp [rev, endpoint, hp]
    intro e he d hd heq
    exact Option.some.inj ((restore _ he).symm.trans ((congrArg rev heq).trans (restore _ hd)))

private theorem pair_sum (hr : r ∈ A) :
    (∑ p : Middle s, ∑ b : Bool,
      if side A r (ends (.inr (p,b))).1 ≠ side A r (ends (.inr (p,b))).2 then 1 else 0) =
      2 * A.card * (s - A.card) + 2 * (A.card - 1) := by
  classical
  let B := univ \ A
  let D := (A ×ˢ B) ∪ (B ×ˢ A)
  let L := ({r} : Finset (Fin s)) ×ˢ A.erase r
  have hAB : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    simp only [disjoint_left, mem_product, B, mem_sdiff, mem_univ, true_and]
    exact fun _ ha hb ↦ hb.1 ha.1
  have hD : D.card = 2 * A.card * (s - A.card) := by
    rw [card_union_of_disjoint hAB, card_product, card_product]
    simp only [B, card_sdiff (subset_univ _), card_univ, Fintype.card_fin]
    ring
  have hL : L.card = A.card - 1 := by
    simp only [L, card_product, card_singleton, one_mul, card_erase_of_mem hr]
  let f := fun x : Fin s × Fin s ↦
    (if x ∈ D then 1 else 0 : ℕ) + (if x ∈ L then 2 else 0)
  have h0 : (∑ x : {p : Fin s × Fin s // ¬p.1 ≠ p.2}, f x) = 0 := by
    apply sum_eq_zero
    rintro ⟨⟨i,j⟩, h⟩ _
    have hij : i = j := not_not.mp h
    subst j
    by_cases hrs : i = r <;> simp [f, D, L, B, hrs, Ne.symm]
  have hsum := Fintype.sum_subtype_add_sum_subtype
    (fun p : Fin s × Fin s ↦ p.1 ≠ p.2) f
  rw [h0, add_zero] at hsum
  calc
    _ = ∑ p : Middle s, f p.1 := by
      apply sum_congr rfl
      rintro ⟨⟨i,j⟩, h⟩ _
      change i ≠ j at h
      rw [Fintype.sum_bool]
      by_cases hi : i = r
      · subst i
        have hj : j ≠ r := Ne.symm h
        by_cases ha : j ∈ A <;> simp [side, ends, hr, ha, f, D, L, B, hj]
      · by_cases ha : i ∈ A <;> by_cases hb : j ∈ A <;>
          simp [side, ends, ha, hb, hi, Ne.symm hi, f, D, L, B]
    _ = ∑ x, f x := hsum
    _ = _ := by
      simp only [f, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
        sum_const, smul_eq_mul, mul_one, hD, hL, mul_comm 2 (A.card - 1)]

private theorem cut_and_forest (hr : r ∈ A) (hq : q ∉ A) :
    ∃ F : Finset (Edge s), IsForest F ∧
      (∀ e ∈ F, side A r (ends e).1 ≠ side A r (ends e).2) ∧
      2 * F.card =
        (univ.filter fun e : Edge s ↦ side A r (ends e).1 ≠ side A r (ends e).2).card +
        2 * A.card * (s + 1 - A.card) := by
  classical
  let F := univ.filter (keep A r q)
  refine ⟨F, keep_forest A r q hr F (fun _ he ↦ (mem_filter.mp he).2), ?_, ?_⟩
  · intro e he
    have hk := (mem_filter.mp he).2
    rcases e with ⟨h,i⟩ | ⟨p,b⟩
    · simp only [keep] at hk
      simp [side, ends, hk.1]
    · cases b
      · simp only [keep] at hk
        simp [side, ends, hk, hr]
      · exact fun he ↦ hk (propext (decide_eq_decide.mp he))
  · have hA : A.card ≤ s := by simpa using card_le_univ A
    have hpos := card_pos.mpr (show A.Nonempty from ⟨r,hr⟩)
    have hout : (∑ i : Fin s, if i ∉ A then 1 else 0 : ℕ) = s - A.card := by
      rw [← card_filter, show univ.filter (fun i : Fin s ↦ i ∉ A) = univ \ A by ext; simp, card_sdiff (subset_univ A)]
      simp
    have hq' : (∑ i : Fin s, if i ∉ A ∧ i = q then 1 else 0 : ℕ) = 1 := by
      rw [sum_eq_single q]
      · simp [hq]
      · intro b _ h
        simp [h]
      · simp
    have hp : (∑ p : Middle s, ∑ b : Bool,
        if keep A r q (.inr (p,b)) then 1 else 0 : ℕ) =
        2 * A.card * (s - A.card) + 2 * (A.card - 1) := by
      rw [← pair_sum A r hr]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro b _
      cases b
      · by_cases h : p.1.1 = r
        · simp [keep, side, ends, h, hr]
        · simp [keep, side, ends, h]
      · simp only [keep, side, ends, ne_eq, decide_eq_decide, eq_iff_iff]
    simp only [F, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
      pair_sum A r hr, hp, Fin.sum_univ_two]
    simp only [keep, ends, side, decide_eq_true_eq, ne_eq, true_and, true_or,
      show (1 : Fin 2) ≠ 0 by decide, false_or, and_true, Bool.true_eq]
    rw [hout, hq']
    rw [show s + 1 - A.card = s - A.card + 1 by omega, mul_add (2 * A.card), mul_one]
    omega

/-- A cut and an acyclic subset give equality at unit prices. -/
theorem attain_score (s : ℕ) (hs : 2 ≤ s) :
    ∃ (c : Vertex s → Bool) (F : Finset (Edge s)), IsForest F ∧
      (∀ e ∈ F, c (ends e).1 ≠ c (ends e).2) ∧
      2 * F.card = (univ.filter fun e : Edge s ↦ c (ends e).1 ≠ c (ends e).2).card +
        (s + 1) ^ 2 / 2 := by
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq
    (show (s + 1) / 2 ≤ (univ : Finset (Fin s)).card by simp; omega)
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (univ \ A).card by
    rw [card_sdiff (subset_univ _), card_univ, Fintype.card_fin]; omega)
  obtain ⟨F, hf, hc, hn⟩ := cut_and_forest A r q hr (mem_sdiff.mp hq).2
  refine ⟨side A r, F, hf, hc, hn.trans ?_⟩
  congr 1
  rcases (show s + 1 = A.card + A.card ∨ s + 1 = A.card + A.card + 1 by omega) with h | h
  · rw [show s + 1 - A.card = A.card by omega, h, show (A.card + A.card)^2 =
        2 * (2 * A.card * A.card) by ring]
    omega
  · rw [show s + 1 - A.card = A.card + 1 by omega, h,
      show (A.card + A.card + 1)^2 = 2 * (2 * A.card * (A.card + 1)) + 1 by ring]
    omega

#print axioms attain_score
#print axioms sparsity

end GraphicRankLimit
