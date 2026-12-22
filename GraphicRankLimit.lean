import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic

/-!
# A sharp limit for the cut space

The graph has two hubs, s terminals and a middle vertex for each ordered pair of distinct terminals.
For a cut P and a forest F in P, the proof bounds 2|F| − |P|.
-/

open Finset

namespace GraphicRankLimit

abbrev Middle (s : ℕ) := {p : Fin s × Fin s // p.1 ≠ p.2}

abbrev Vertex (s : ℕ) := Fin s ⊕ (Fin 2 ⊕ Middle s)

abbrev Edge (s : ℕ) := (Fin 2 × Fin s) ⊕ (Middle s × Bool)

def ends {s : ℕ} : Edge s → Vertex s × Vertex s
  | .inl (h, i) => (.inr (.inl h), .inl i)
  | .inr (p, false) => (.inr (.inr p), .inl p.1.1)
  | .inr (p, true) => (.inr (.inr p), .inl p.1.2)

private theorem separated_product_eq {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (f : X → Bool) (g : Y → Bool) :
    (univ.filter fun p : X × Y ↦ f p.1 ≠ g p.2).card =
      (univ.filter fun x ↦ f x = true).card *
        (univ.filter fun y ↦ g y = false).card +
      (univ.filter fun x ↦ f x = false).card *
        (univ.filter fun y ↦ g y = true).card := by
  classical
  let XT := univ.filter fun x ↦ f x = true
  let XF := univ.filter fun x ↦ f x = false
  let YT := univ.filter fun y ↦ g y = true
  let YF := univ.filter fun y ↦ g y = false
  have hset : univ.filter (fun p : X × Y ↦ f p.1 ≠ g p.2) =
      XT ×ˢ YF ∪ XF ×ˢ YT := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_product]
    simp only [XT, XF, YT, YF, mem_filter, mem_univ, true_and]
    cases f p.1 <;> cases g p.2 <;> simp
  rw [hset, card_union_of_disjoint]
  · simp [XT, XF, YT, YF]
  · rw [disjoint_left]
    intro p hp hq
    rw [mem_product] at hp hq
    have := (mem_filter.mp hp.1).2
    have := (mem_filter.mp hq.1).2
    simp_all [XT, XF]

private theorem middle_separated_eq (s : ℕ) (c : Vertex s → Bool) :
    (univ.filter fun p : Middle s ↦ c (.inl p.1.1) ≠ c (.inl p.1.2)).card =
      2 * (univ.filter fun i : Fin s ↦ c (.inl i) = true).card *
        (univ.filter fun i : Fin s ↦ c (.inl i) = false).card := by
  classical
  let A := univ.filter fun p : Middle s ↦ c (.inl p.1.1) ≠ c (.inl p.1.2)
  let B := univ.filter fun p : Fin s × Fin s ↦ c (.inl p.1) ≠ c (.inl p.2)
  have himage : A.image Subtype.val = B := by
    ext p
    simp only [mem_image, mem_filter, mem_univ, true_and, B]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (mem_filter.mp hq).2
    · intro hp
      have hne : p.1 ≠ p.2 := by
        intro heq
        exact hp (congrArg (fun i ↦ c (.inl i)) heq)
      exact ⟨⟨p, hne⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
  change A.card = _
  have hcard : A.card = B.card := by
    rw [← himage, card_image_of_injective _ Subtype.val_injective]
  rw [hcard, separated_product_eq (fun i ↦ c (.inl i)) (fun i ↦ c (.inl i))]
  ring

set_option maxHeartbeats 800000 in
private theorem base_cut_bound (s : ℕ) (c : Vertex s → Bool) :
    let A := univ.filter fun p : Middle s ↦ c (.inl p.1.1) ≠ c (.inl p.1.2)
    let Q := univ.filter fun e : Fin 2 × Fin s ↦
      c (ends (.inl e : Edge s)).1 ≠ c (ends (.inl e : Edge s)).2
    A.card + 2 * s ≤ Q.card + (s + 1) ^ 2 / 2 := by
  classical
  dsimp only
  let a := (univ.filter fun i : Fin s ↦ c (.inl i) = true).card
  let b := (univ.filter fun i : Fin s ↦ c (.inl i) = false).card
  let t := (univ.filter fun h : Fin 2 ↦ c (.inr (.inl h)) = true).card
  let u := (univ.filter fun h : Fin 2 ↦ c (.inr (.inl h)) = false).card
  have hab : a + b = s := by
    rw [← card_union_of_disjoint]
    · have : (univ.filter fun i : Fin s ↦ c (.inl i) = true) ∪
          (univ.filter fun i : Fin s ↦ c (.inl i) = false) = univ := by
          ext i
          simp [Bool.eq_false_or_eq_true]
      simp [a, b, this]
    · rw [disjoint_left]
      simp [a, b]
  have htu : t + u = 2 := by
    rw [← card_union_of_disjoint]
    · have : (univ.filter fun h : Fin 2 ↦ c (.inr (.inl h)) = true) ∪
          (univ.filter fun h : Fin 2 ↦ c (.inr (.inl h)) = false) = univ := by
          ext h
          simp [Bool.eq_false_or_eq_true]
      simp [t, u, this]
    · rw [disjoint_left]
      simp [t, u]
  have hA : (univ.filter fun p : Middle s ↦
      c (.inl p.1.1) ≠ c (.inl p.1.2)).card = 2 * a * b :=
    middle_separated_eq s c
  have hQ : (univ.filter fun e : Fin 2 × Fin s ↦
      c (ends (.inl e : Edge s)).1 ≠ c (ends (.inl e : Edge s)).2).card =
      t * b + u * a := by
    simpa [a, b, t, u, ends, Nat.mul_comm] using
      separated_product_eq (fun h : Fin 2 ↦ c (.inr (.inl h)))
        (fun i : Fin s ↦ c (.inl i))
  have ht : t ≤ 2 := by omega
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rw [hA, hQ]
  rcases ht_cases with ht0 | ht1 | ht2
  · have hu : u = 2 := by omega
    have hhalf : 2 * b * (a + 1) ≤ (s + 1) ^ 2 / 2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      calc
        2 * b * (a + 1) * 2 = 4 * b * (a + 1) := by ring
        _ ≤ (b + (a + 1)) ^ 2 := four_mul_le_sq_add _ _
        _ = (s + 1) ^ 2 := by rw [← hab]; ring
    nlinarith
  · have hu : u = 1 := by omega
    have hhalf : 2 * a * b + s ≤ (s + 1) ^ 2 / 2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      calc
        (2 * a * b + s) * 2 = 4 * a * b + 2 * s := by ring
        _ ≤ (a + b) ^ 2 + 2 * s := by gcongr; exact four_mul_le_sq_add _ _
        _ ≤ (s + 1) ^ 2 := by rw [hab]; nlinarith
    nlinarith
  · have hu : u = 0 := by omega
    have hhalf : 2 * a * (b + 1) ≤ (s + 1) ^ 2 / 2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      calc
        2 * a * (b + 1) * 2 = 4 * a * (b + 1) := by ring
        _ ≤ (a + (b + 1)) ^ 2 := four_mul_le_sq_add _ _
        _ = (s + 1) ^ 2 := by rw [← hab]; ring
    nlinarith

set_option maxHeartbeats 800000 in
private theorem middle_count_bound (s : ℕ) (c : Vertex s → Bool) (F : Finset (Edge s))
    (hcut : ∀ e ∈ F, c (ends e).1 ≠ c (ends e).2) :
    let P := univ.filter fun e : Edge s ↦ c (ends e).1 ≠ c (ends e).2
    let Q := univ.filter fun e : Fin 2 × Fin s ↦
      c (ends (.inl e : Edge s)).1 ≠ c (ends (.inl e : Edge s)).2
    let A := univ.filter fun p : Middle s ↦ c (.inl p.1.1) ≠ c (.inl p.1.2)
    let M : Finset (Middle s) := by
      classical
      exact univ.filter fun p : Middle s ↦
        ((Sum.inr (p, false) : Edge s) ∈ F ∨ (Sum.inr (p, true) : Edge s) ∈ F)
    2 * M.card + Q.card ≤ P.card + A.card := by
  classical
  dsimp only
  let P := univ.filter fun e : Edge s ↦ c (ends e).1 ≠ c (ends e).2
  let Q := univ.filter fun e : Fin 2 × Fin s ↦
    c (ends (.inl e : Edge s)).1 ≠ c (ends (.inl e : Edge s)).2
  let A := univ.filter fun p : Middle s ↦ c (.inl p.1.1) ≠ c (.inl p.1.2)
  let M := univ.filter fun p : Middle s ↦
    ((Sum.inr (p, false) : Edge s) ∈ F ∨ (Sum.inr (p, true) : Edge s) ∈ F)
  have hlocal (p : Middle s) :
      2 * (if p ∈ M then 1 else 0) ≤
        (if (.inr (p, false) : Edge s) ∈ P then 1 else 0) +
        (if (.inr (p, true) : Edge s) ∈ P then 1 else 0) +
        (if p ∈ A then 1 else 0) := by
    by_cases hpM : p ∈ M
    · rcases (mem_filter.mp hpM).2 with hpF | hpF
      · have hpP : (.inr (p, false) : Edge s) ∈ P :=
          mem_filter.mpr ⟨mem_univ _, hcut _ hpF⟩
        by_cases hpA : p ∈ A
        · simp [hpM, hpP, hpA]
        · have hterm : c (.inl p.1.1) = c (.inl p.1.2) := by simpa [A] using hpA
          have hpP' : (.inr (p, true) : Edge s) ∈ P := by
            simpa [P, ends, hterm] using (mem_filter.mp hpP).2
          simp [hpM, hpP, hpP']
      · have hpP : (.inr (p, true) : Edge s) ∈ P :=
          mem_filter.mpr ⟨mem_univ _, hcut _ hpF⟩
        by_cases hpA : p ∈ A
        · simp [hpM, hpP, hpA]
        · have hterm : c (.inl p.1.1) = c (.inl p.1.2) := by simpa [A] using hpA
          have hpP' : (.inr (p, false) : Edge s) ∈ P := by
            simpa [P, ends, hterm] using (mem_filter.mp hpP).2
          simp [hpM, hpP, hpP']
    · simp [hpM]
  have hindicator {X : Type} [Fintype X] [DecidableEq X] (S : Finset X) :
      S.card = ∑ x, if x ∈ S then 1 else 0 := by
    rw [← sum_filter]
    simp
  let D := ∑ p : Middle s, ((if (.inr (p, false) : Edge s) ∈ P then 1 else 0) +
    (if (.inr (p, true) : Edge s) ∈ P then 1 else 0))
  have hMA : 2 * M.card ≤ D + A.card := by
    rw [hindicator M, hindicator A]
    calc
      2 * ∑ p : Middle s, (if p ∈ M then 1 else 0) =
          ∑ p : Middle s, 2 * (if p ∈ M then 1 else 0) := by rw [mul_sum]
      _ ≤ ∑ p : Middle s,
          ((if (.inr (p, false) : Edge s) ∈ P then 1 else 0) +
          (if (.inr (p, true) : Edge s) ∈ P then 1 else 0) +
          (if p ∈ A then 1 else 0)) := sum_le_sum fun p _ ↦ hlocal p
      _ = D + ∑ p : Middle s, (if p ∈ A then 1 else 0) := by
        simp only [D, sum_add_distrib]
  have hP : P.card = Q.card + D := by
    rw [hindicator P, hindicator Q]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, D]
    congr 1
    · apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro i _
      simp [P, Q]
    · apply sum_congr rfl
      intro p _
      rw [Fintype.sum_bool]
      simp only [P, Q, mem_filter, mem_univ, true_and]
      omega
  change 2 * M.card + Q.card ≤ P.card + A.card
  omega

/-- Each nonempty vertex set contains more vertices than forest edges. -/
def IsForest {s : ℕ} (F : Finset (Edge s)) : Prop :=
  ∀ S : Finset (Vertex s), S.Nonempty →
    (F.filter fun e ↦ (ends e).1 ∈ S ∧ (ends e).2 ∈ S).card < S.card

private theorem forest_group_bound (s : ℕ) (c : Vertex s → Bool) (F : Finset (Edge s))
    (hcut : ∀ e ∈ F, c (ends e).1 ≠ c (ends e).2) (hforest : IsForest F) :
    let M : Finset (Middle s) := by
      classical
      exact univ.filter fun p : Middle s ↦
        ((Sum.inr (p, false) : Edge s) ∈ F ∨ (Sum.inr (p, true) : Edge s) ∈ F)
    let A := univ.filter fun p : Middle s ↦ c (.inl p.1.1) ≠ c (.inl p.1.2)
    let Q := univ.filter fun e : Fin 2 × Fin s ↦
      c (ends (.inl e : Edge s)).1 ≠ c (ends (.inl e : Edge s)).2
    F.card + 2 ≤ M.card + s + 2 ∨
      A.card = 0 ∧ Q.card = 2 * s ∧ F.card + 1 ≤ M.card + s + 2 := by
  classical
  dsimp only
  let M := univ.filter fun p : Middle s ↦
    ((Sum.inr (p, false) : Edge s) ∈ F ∨ (Sum.inr (p, true) : Edge s) ∈ F)
  let A := univ.filter fun p : Middle s ↦ c (.inl p.1.1) ≠ c (.inl p.1.2)
  let Q := univ.filter fun e : Fin 2 × Fin s ↦
    c (ends (.inl e : Edge s)).1 ≠ c (ends (.inl e : Edge s)).2
  let S (b : Bool) := univ.filter fun v : Vertex s ↦
    match v with
    | .inl i => c (.inl i) = b
    | .inr (.inl h) => c (.inr (.inl h)) ≠ b
    | .inr (.inr p) => p ∈ M ∧ c (.inr (.inr p)) ≠ b
  let R (b : Bool) := F.filter fun e ↦ (ends e).1 ∈ S b ∧ (ends e).2 ∈ S b
  have hindicator {X : Type} [Fintype X] [DecidableEq X] (T : Finset X) :
      T.card = ∑ x, if x ∈ T then 1 else 0 := by
    rw [← sum_filter]
    simp
  have hpoint (v : Vertex s) :
      (if v ∈ S false then 1 else 0) + (if v ∈ S true then 1 else 0) =
        match v with
        | .inl _ => 1
        | .inr (.inl _) => 1
        | .inr (.inr p) => if p ∈ M then 1 else 0 := by
    rcases v with i | h | p
    · cases hi : c (.inl i) <;> simp [S, hi]
    · cases hh : c (.inr (.inl h)) <;> simp [S, hh]
    · by_cases hp : p ∈ M <;> cases hm : c (.inr (.inr p)) <;> simp [S, hp, hm]
  have hS : (S false).card + (S true).card = s + 2 + M.card := by
    rw [hindicator (S false), hindicator (S true), ← sum_add_distrib]
    simp_rw [hpoint]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [← hindicator M, Nat.add_assoc]
  have hRunion : R false ∪ R true = F := by
    ext e
    rw [mem_union]
    constructor
    · rintro (he | he)
      · exact (mem_filter.mp he).1
      · exact (mem_filter.mp he).1
    · intro he
      have hc := hcut e he
      rcases e with ⟨h, i⟩ | ⟨p, b⟩
      · cases hi : c (.inl i) <;> cases hh : c (.inr (.inl h)) <;>
          simp [S, R, ends, hi, hh, he] at hc ⊢
      · cases b
        · cases hi : c (.inl p.1.1) <;> cases hm : c (.inr (.inr p)) <;>
            simp [S, M, R, ends, hi, hm, he] at hc ⊢
        · cases hi : c (.inl p.1.2) <;> cases hm : c (.inr (.inr p)) <;>
            simp [S, M, R, ends, hi, hm, he] at hc ⊢
  have hSdisjoint : Disjoint (S false) (S true) := by
    rw [disjoint_left]
    intro v hv0 hv1
    rcases v with i | h | p
    · simp [S] at hv0 hv1
      simp_all
    · simp [S] at hv0 hv1
      simp_all
    · simp [S] at hv0 hv1
      simp_all
  have hRdisjoint : Disjoint (R false) (R true) := by
    rw [disjoint_left]
    intro e he0 he1
    have h0 := (mem_filter.mp he0).2
    have h1 := (mem_filter.mp he1).2
    exact (disjoint_left.mp hSdisjoint) h0.1 h1.1
  have hR : (R false).card + (R true).card = F.card := by
    rw [← card_union_of_disjoint hRdisjoint, hRunion]
  by_cases h0 : (S false).Nonempty
  · by_cases h1 : (S true).Nonempty
    · left
      have hf0 := hforest (S false) h0
      have hf1 := hforest (S true) h1
      change (R false).card < (S false).card at hf0
      change (R true).card < (S true).card at hf1
      change F.card + 2 ≤ M.card + s + 2
      omega
    · right
      have hS1 : S true = ∅ := not_nonempty_iff_eq_empty.mp h1
      have hterm (i : Fin s) : c (.inl i) = false := by
        cases hi : c (.inl i)
        · rfl
        · have : (.inl i : Vertex s) ∈ S true := by simp [S, hi]
          simp [hS1] at this
      have hhub (h : Fin 2) : c (.inr (.inl h)) = true := by
        cases hh : c (.inr (.inl h))
        · have : (.inr (.inl h) : Vertex s) ∈ S true := by simp [S, hh]
          simp [hS1] at this
        · rfl
      have hA0 : A.card = 0 := by simp [A, hterm]
      have hQall : Q.card = 2 * s := by simp [Q, ends, hterm, hhub]
      have hf0 := hforest (S false) h0
      change (R false).card < (S false).card at hf0
      have hR1 : R true = ∅ := by simp [R, hS1]
      rw [hR1, card_empty, add_zero] at hR
      change A.card = 0 ∧ Q.card = 2 * s ∧ F.card + 1 ≤ M.card + s + 2
      exact ⟨hA0, hQall, by omega⟩
  · have hS0 : S false = ∅ := not_nonempty_iff_eq_empty.mp h0
    right
    have hterm (i : Fin s) : c (.inl i) = true := by
      cases hi : c (.inl i)
      · have : (.inl i : Vertex s) ∈ S false := by simp [S, hi]
        simp [hS0] at this
      · rfl
    have hhub (h : Fin 2) : c (.inr (.inl h)) = false := by
      cases hh : c (.inr (.inl h))
      · rfl
      · have : (.inr (.inl h) : Vertex s) ∈ S false := by simp [S, hh]
        simp [hS0] at this
    have hA0 : A.card = 0 := by simp [A, hterm]
    have hQall : Q.card = 2 * s := by simp [Q, ends, hterm, hhub]
    have h1 : (S true).Nonempty := by
      exact ⟨(.inr (.inl 0) : Vertex s), by simp [S, hhub]⟩
    have hf1 := hforest (S true) h1
    change (R true).card < (S true).card at hf1
    have hR0 : R false = ∅ := by simp [R, hS0]
    rw [hR0, card_empty, zero_add] at hR
    change A.card = 0 ∧ Q.card = 2 * s ∧ F.card + 1 ≤ M.card + s + 2
    exact ⟨hA0, hQall, by omega⟩

theorem graphic_rank_limit_exact (s : ℕ) (hs : 2 ≤ s) (c : Vertex s → Bool)
    (F : Finset (Edge s)) (hcut : ∀ e ∈ F, c (ends e).1 ≠ c (ends e).2)
    (hforest : IsForest F) :
    2 * F.card -
      (univ.filter fun e : Edge s ↦ c (ends e).1 ≠ c (ends e).2).card ≤
        (s + 1) ^ 2 / 2 := by
  classical
  let P := univ.filter fun e : Edge s ↦ c (ends e).1 ≠ c (ends e).2
  let Q := univ.filter fun e : Fin 2 × Fin s ↦
    c (ends (.inl e : Edge s)).1 ≠ c (ends (.inl e : Edge s)).2
  let A := univ.filter fun p : Middle s ↦ c (.inl p.1.1) ≠ c (.inl p.1.2)
  let M := univ.filter fun p : Middle s ↦
    ((Sum.inr (p, false) : Edge s) ∈ F ∨ (Sum.inr (p, true) : Edge s) ∈ F)
  have hmiddle : 2 * M.card + Q.card ≤ P.card + A.card :=
    middle_count_bound s c F hcut
  have hbase : A.card + 2 * s ≤ Q.card + (s + 1) ^ 2 / 2 :=
    base_cut_bound s c
  have hgroups := forest_group_bound s c F hcut hforest
  change 2 * F.card - P.card ≤ (s + 1) ^ 2 / 2
  rcases hgroups with htwo | ⟨hA, hQ, hone⟩
  · change F.card + 2 ≤ M.card + s + 2 at htwo
    omega
  · change A.card = 0 at hA
    change Q.card = 2 * s at hQ
    change F.card + 1 ≤ M.card + s + 2 at hone
    have hsmall : 2 ≤ (s + 1) ^ 2 / 2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      nlinarith
    omega

#print axioms graphic_rank_limit_exact

theorem graphic_rank_exceeds_two_thirds (s : ℕ) (hs : 7 ≤ s)
    (c : Vertex s → Bool) (F : Finset (Edge s))
    (hcut : ∀ e ∈ F, c (ends e).1 ≠ c (ends e).2) (hforest : IsForest F) :
    2 * (2 * s ^ 2) < 3 *
      (2 * s ^ 2 +
        (univ.filter fun e : Edge s ↦ c (ends e).1 ≠ c (ends e).2).card -
        2 * F.card) := by
  have hlimit := graphic_rank_limit_exact s (by omega) c F hcut hforest
  have hdiv := Nat.div_mul_le_self ((s + 1) ^ 2) 2
  have hbound : 3 * ((s + 1) ^ 2 / 2) < 2 * s ^ 2 := by
    nlinarith
  omega

#print axioms graphic_rank_exceeds_two_thirds

private theorem middle_count (s : ℕ) : Fintype.card (Middle s) = s * (s - 1) := by
  let diagonal : {p : Fin s × Fin s // p.1 = p.2} ≃ Fin s := {
    toFun p := p.1.1
    invFun i := ⟨(i, i), rfl⟩
    left_inv := by
      rintro ⟨⟨i, j⟩, hij⟩
      simp only at hij
      subst j
      rfl
    right_inv _ := rfl
  }
  have hdiag : Fintype.card {p : Fin s × Fin s // p.1 = p.2} = s := by
    rw [Fintype.card_congr diagonal, Fintype.card_fin]
  simp only [Middle, Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
  rw [hdiag]
  rw [Nat.mul_sub_left_distrib]
  simp

theorem edge_count (s : ℕ) : Fintype.card (Edge s) = 2 * s ^ 2 := by
  simp only [Edge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, middle_count]
  cases s with
  | zero => simp
  | succ s =>
      rw [Nat.succ_mul, Nat.succ_sub_one]
      ring

end GraphicRankLimit
