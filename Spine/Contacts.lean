import RailFold.Blocks
import PrefixAssignment
import FourLegCuts

/-!
# Integer contacts on a tight spine

The quotient on full blocks has one or two forward contacts at each block.
An integer grid expands these contacts into edge copies at the two path tips.
-/

open scoped BigOperators

namespace Spine

open Finset FractionalCuts RailFold TightChain RailBridge
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [LinearOrder I]
  [BoundedOrder I] [Nontrivial I]
variable (L : I → ℕ)

abbrev City := RailFold.BlockCity L

/-- The two ports of one block. They agree for a singleton block. -/
def tip (p : I × Bool) : City L :=
  ⟨p.1, if p.2 then Fin.last (L p.1) else 0⟩

/-- Total weight between two different full blocks. -/
def quotient (y : City L → City L → ℝ) (i j : I) : ℝ :=
  if i = j then 0 else TightChain.bundleMass y i j

omit [LinearOrder I] [BoundedOrder I] [Nontrivial I] in
lemma quotient_symm {y : City L → City L → ℝ} (hy : SubtourFeasible y) (i j : I) :
    quotient L y i j = quotient L y j i := by
  by_cases hij : i = j
  · simp [quotient, hij]
  · rw [quotient, quotient, if_neg hij, if_neg (Ne.symm hij)]
    unfold TightChain.bundleMass
    rw [Finset.sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => hy.symm _ _

omit [LinearOrder I] [BoundedOrder I] [Nontrivial I] in
lemma quotient_nonneg {y : City L → City L → ℝ} (hy : SubtourFeasible y) (i j : I) :
    0 ≤ quotient L y i j := by
  by_cases hij : i = j
  · simp [quotient, hij]
  · simp only [quotient, hij, ↓reduceIte]
    exact sum_nonneg fun u _ => sum_nonneg fun v _ => hy.nonneg _ _

omit [LinearOrder I] [BoundedOrder I] [Nontrivial I] in
lemma quotient_cut {y : City L → City L → ℝ} (S : Finset I) :
    cutWeight (quotient L y) S =
      cutWeight y (TightChain.armUnion (fun i => Fin (L i + 1)) S) := by
  change cutWeight (quotient L y) S =
    cutWeight y (univ.filter fun p : City L => p.1 ∈ S)
  rw [TightChain.cutWeight_block_set]
  unfold cutWeight crossWeight
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := by
    intro h
    subst j
    exact (Finset.mem_compl.mp hj) hi
  simp [quotient, hij, TightChain.armUnion]

omit [LinearOrder I] [BoundedOrder I] [Nontrivial I] in
lemma quotient_feasible {y : City L → City L → ℝ} (hy : SubtourFeasible y)
    (hblock : ∀ i, cutWeight y (TightChain.armUnion
      (fun i => Fin (L i + 1)) {i}) = 2) :
    SubtourFeasible (quotient L y) := by
  refine ⟨quotient_symm L hy, fun i => by simp [quotient], quotient_nonneg L hy, ?_, ?_⟩
  · intro i
    unfold degree
    rw [quotient_cut]
    exact hblock i
  · intro S hS hSne
    rw [quotient_cut]
    apply hy.subtour
    · obtain ⟨i, hi⟩ := hS
      exact ⟨⟨i, 0⟩, by simp [TightChain.armUnion, hi]⟩
    · intro hEq
      have hSI : S = univ := by
        ext i
        constructor
        · exact fun _ => mem_univ i
        · intro _
          have hv : (⟨i, 0⟩ : City L) ∈ TightChain.armUnion
              (fun i => Fin (L i + 1)) S := by rw [hEq]; exact mem_univ _
          simpa [TightChain.armUnion] using hv
      exact hSne hSI

omit [Nontrivial I] in
lemma quotient_prefix {y : City L → City L → ℝ}
    (hpref : ∀ i : I, i ≠ ⊤ →
      cutWeight y (TightChain.armUnion (fun i => Fin (L i + 1))
        (univ.filter fun j => j ≤ i)) = 2) :
    ∀ i : I, i ≠ ⊤ → cutWeight (quotient L y) (univ.filter fun j => j ≤ i) = 2 := by
  intro i hi
  rw [quotient_cut]
  exact hpref i hi

omit [LinearOrder I] [BoundedOrder I] [Nontrivial I] in
/-- A unit path has no contact at a strict interior city. -/
lemma endpoint_of_positive {y : City L → City L → ℝ} (hy : SubtourFeasible y)
    (hstep : ∀ i (k : Fin (L i)),
      y ⟨i, k.castSucc⟩ ⟨i, k.succ⟩ = 1)
    {i j : I} {u : Fin (L i + 1)} {v : Fin (L j + 1)}
    (hij : i ≠ j) (hpos : 0 < y ⟨i, u⟩ ⟨j, v⟩) :
    u = 0 ∨ u = Fin.last (L i) := by
  by_contra h
  push_neg at h
  let z : City L := ⟨j, v⟩
  have hz : z ∉ RailFold.cities (RailFold.blockPath L i) := by
    rw [RailFold.eq_cities]
    rintro ⟨a, ha⟩
    have hfst := congrArg Sigma.fst ha
    simp [z, RailFold.blockPath] at hfst
    exact hij hfst.symm
  have hzero := RailFold.internal_zero hy (hstep i) u h.1 h.2 hz
  simp [RailFold.blockPath, z] at hzero
  linarith [hy.symm (⟨i, u⟩ : City L) (⟨j, v⟩ : City L)]

omit [Fintype I] [DecidableEq I] [LinearOrder I] [BoundedOrder I]
  [Nontrivial I] in
lemma tip_eq_of_endpoint {i : I} {u : Fin (L i + 1)}
    (h : u = 0 ∨ u = Fin.last (L i)) :
    tip L (i, decide (u = Fin.last (L i))) = ⟨i, u⟩ := by
  rcases h with rfl | rfl
  · by_cases hz : (0 : Fin (L i + 1)) = Fin.last (L i)
    · simp [tip, hz]
    · simp [tip, hz]
  · simp [tip]

omit [LinearOrder I] [BoundedOrder I] in
/-- The sum of all internal path tables equals the restriction to one block. -/
lemma sum_pathPart {y : City L → City L → ℝ} (hy : SubtourFeasible y)
    (hstep : ∀ i (k : Fin (L i)),
      y ⟨i, k.castSucc⟩ ⟨i, k.succ⟩ = 1) (u v : City L) :
    (∑ i, RailFold.pathPart (RailFold.blockPath L i) u v) =
      if u.1 = v.1 then y u v else 0 := by
  rcases u with ⟨i, u⟩
  rcases v with ⟨j, v⟩
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, Finset.sum_eq_single i]
    · let z : City L := ⟨(Classical.choose (exists_ne i)), 0⟩
      have hz : z ∉ RailFold.cities (RailFold.blockPath L i) := by
        rw [RailFold.eq_cities]
        rintro ⟨a, ha⟩
        have hfst := congrArg Sigma.fst ha
        simp [z, RailFold.blockPath] at hfst
        exact (Classical.choose_spec (exists_ne i)) hfst
      exact (RailFold.inside_path hy (hstep i) hz
        (RailFold.mem_cities (RailFold.blockPath L i) u)
        (RailFold.mem_cities (RailFold.blockPath L i) v)).symm
    · intro k _ hki
      apply RailFold.path_zero
      rw [RailFold.eq_cities]
      rintro ⟨a, ha⟩
      exact hki (congrArg Sigma.fst ha).symm

    · exact fun hi => (hi (mem_univ i)).elim
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · subst k
      rw [RailFold.path_symm]
      apply RailFold.path_zero
      rw [RailFold.eq_cities]
      rintro ⟨a, ha⟩
      exact hij (congrArg Sigma.fst ha).symm
    · apply RailFold.path_zero
      rw [RailFold.eq_cities]
      rintro ⟨a, ha⟩
      exact hki (congrArg Sigma.fst ha).symm

omit [LinearOrder I] [BoundedOrder I] [Nontrivial I] in
lemma pathPart_tip_sum (i : I) (b : Bool) (hL : 0 < L i) :
    (∑ v : City L,
      RailFold.pathPart (RailFold.blockPath L i) (tip L (i, b)) v) = 1 := by
  unfold RailFold.pathPart
  rw [sum_comm]
  simp_rw [FractionalCuts.sum_edgeInd]
  cases b
  · let k : Fin (L i) := ⟨0, hL⟩
    rw [sum_eq_single k]
    · simp [tip, RailFold.blockPath, k, Fin.ext_iff, hL]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := by
        intro he
        apply hj
        exact Fin.ext he
      simp [tip, RailFold.blockPath, Fin.ext_iff, hj0, Ne.symm hj0]
    · exact fun hk => (hk (mem_univ k)).elim
  · let k : Fin (L i) := ⟨L i - 1, Nat.sub_lt (by omega) (by omega)⟩
    rw [sum_eq_single k]
    · have hsub : L i - 1 + 1 = L i := Nat.sub_add_cancel hL
      have hne : L i ≠ L i - 1 := by omega
      simp [tip, RailFold.blockPath, k, Fin.ext_iff, hL, hsub, hne]
    · intro j _ hj
      have hjlast : j.val ≠ L i - 1 := by
        intro he
        apply hj
        exact Fin.ext he
      have hjL : j.val ≠ L i := Nat.ne_of_lt j.isLt
      have hjSucc : L i ≠ j.val + 1 := by
        intro he
        apply hjlast
        omega
      simp [tip, RailFold.blockPath, k, Fin.ext_iff, hjL, hjSucc,
        Ne.symm hjL, Ne.symm hjSucc]
    · exact fun hk => (hk (mem_univ k)).elim

omit [Fintype I] [DecidableEq I] [LinearOrder I] [BoundedOrder I]
  [Nontrivial I] in
lemma tip_eq_iff {p z : I × Bool} (hL : 0 < L p.1) :
    tip L z = tip L p ↔ z = p := by
  rcases p with ⟨i, b⟩
  rcases z with ⟨j, c⟩
  change 0 < L i at hL
  constructor
  · intro h
    have hij : j = i := congrArg Sigma.fst h
    subst j
    have hne : (0 : Fin (L i + 1)) ≠ Fin.last (L i) := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_zero, Fin.val_last] at hv
      exact hL.ne' hv.symm
    cases b <;> cases c <;> simp_all [tip]
  · exact congrArg (tip L)

omit [Fintype I] [LinearOrder I] [BoundedOrder I] [Nontrivial I] in
lemma split_incident_ports {E : Type} [Fintype E] [DecidableEq E]
    (leftBlock rightBlock : E → I) (q : ℕ)
    (hne : ∀ e, leftBlock e ≠ rightBlock e)
    (pick : I → Finset E)
    (hpick : ∀ i, pick i ⊆
      (univ.filter fun e => leftBlock e = i) ∪
        (univ.filter fun e => rightBlock e = i))
    (hpickcard : ∀ i, (pick i).card = q)
    (hincident : ∀ i,
      ((univ.filter fun e => leftBlock e = i) ∪
        (univ.filter fun e => rightBlock e = i)).card = 2 * q) (p : I × Bool) :
    (univ.filter fun e =>
      (leftBlock e, decide (e ∉ pick (leftBlock e))) = p).card +
    (univ.filter fun e =>
      (rightBlock e, decide (e ∉ pick (rightBlock e))) = p).card = q := by
  let A := univ.filter fun e =>
    (leftBlock e, decide (e ∉ pick (leftBlock e))) = p
  let B := univ.filter fun e =>
    (rightBlock e, decide (e ∉ pick (rightBlock e))) = p
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    have ha1 : leftBlock e = p.1 := congrArg Prod.fst (mem_filter.mp heA).2
    have hb1 : rightBlock e = p.1 := congrArg Prod.fst (mem_filter.mp heB).2
    exact hne e (ha1.trans hb1.symm)
  change A.card + B.card = q
  have hcard := card_union_of_disjoint hd
  cases hp : p.2
  · have heq : A ∪ B = pick p.1 := by
      ext e
      simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (ha | hb)
        · have hl : leftBlock e = p.1 := congrArg Prod.fst ha
          have hbit : decide (e ∉ pick (leftBlock e)) = false := by
            rw [show false = p.2 from hp.symm]
            exact congrArg Prod.snd ha
          have he : e ∈ pick (leftBlock e) := by simpa using hbit
          simpa [hl] using he
        · have hr : rightBlock e = p.1 := congrArg Prod.fst hb
          have hbit : decide (e ∉ pick (rightBlock e)) = false := by
            rw [show false = p.2 from hp.symm]
            exact congrArg Prod.snd hb
          have he : e ∈ pick (rightBlock e) := by simpa using hbit
          simpa [hr] using he
      · intro he
        rcases mem_union.mp (hpick p.1 he) with hl | hr
        · left
          apply Prod.ext
          · exact (mem_filter.mp hl).2
          · simp [hp, he, (mem_filter.mp hl).2]
        · right
          apply Prod.ext
          · exact (mem_filter.mp hr).2
          · simp [hp, he, (mem_filter.mp hr).2]
    rw [heq, hpickcard] at hcard
    omega
  · have heq : A ∪ B =
        ((univ.filter fun e => leftBlock e = p.1) ∪
          (univ.filter fun e => rightBlock e = p.1)) \ pick p.1 := by
      ext e
      simp only [A, B, mem_union, mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro (ha | hb)
        · have hl : leftBlock e = p.1 := congrArg Prod.fst ha
          have hbit : decide (e ∉ pick (leftBlock e)) = true := by
            rw [show true = p.2 from hp.symm]
            exact congrArg Prod.snd ha
          have he : e ∉ pick p.1 := by simpa [hl] using hbit
          exact ⟨Or.inl hl, he⟩
        · have hr : rightBlock e = p.1 := congrArg Prod.fst hb
          have hbit : decide (e ∉ pick (rightBlock e)) = true := by
            rw [show true = p.2 from hp.symm]
            exact congrArg Prod.snd hb
          have he : e ∉ pick p.1 := by simpa [hr] using hbit
          exact ⟨Or.inr hr, he⟩
      · rintro ⟨hi, he⟩
        rcases hi with hl | hr
        · left
          apply Prod.ext
          · exact hl
          · simp [hp, he, hl]
        · right
          apply Prod.ext
          · exact hr
          · simp [hp, he, hr]
    rw [heq, Finset.card_sdiff (hpick p.1), hincident, hpickcard] at hcard
    omega

omit [Fintype I] [LinearOrder I] [BoundedOrder I] [Nontrivial I] in
lemma split_incident_ports_of_labels {E : Type} [Fintype E] [DecidableEq E]
    (leftBlock rightBlock : E → I) (q : ℕ)
    (hne : ∀ e, leftBlock e ≠ rightBlock e)
    (pick : I → Finset E)
    (hpick : ∀ i, pick i ⊆
      (univ.filter fun e => leftBlock e = i) ∪
        (univ.filter fun e => rightBlock e = i))
    (hpickcard : ∀ i, (pick i).card = q)
    (hincident : ∀ i,
      ((univ.filter fun e => leftBlock e = i) ∪
        (univ.filter fun e => rightBlock e = i)).card = 2 * q)
    (a b : E → I × Bool) (p : I × Bool)
    (haBlock : ∀ e, (a e).1 = leftBlock e)
    (hbBlock : ∀ e, (b e).1 = rightBlock e)
    (ha : ∀ e, leftBlock e = p.1 →
      a e = (leftBlock e, decide (e ∉ pick (leftBlock e))))
    (hb : ∀ e, rightBlock e = p.1 →
      b e = (rightBlock e, decide (e ∉ pick (rightBlock e)))) :
    (univ.filter fun e => a e = p).card +
      (univ.filter fun e => b e = p).card = q := by
  have haeq : (univ.filter fun e : E => a e = p) =
      univ.filter (fun e : E =>
        (leftBlock e, decide (e ∉ pick (leftBlock e))) = p) := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro he
      have hi : leftBlock e = p.1 := (haBlock e).symm.trans (congrArg Prod.fst he)
      rw [← he, ha e hi]
    · intro he
      have hi : leftBlock e = p.1 := congrArg Prod.fst he
      rw [ha e hi, he]
  have hbeq : (univ.filter fun e : E => b e = p) =
      univ.filter (fun e : E =>
        (rightBlock e, decide (e ∉ pick (rightBlock e))) = p) := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro he
      have hi : rightBlock e = p.1 := (hbBlock e).symm.trans (congrArg Prod.fst he)
      rw [← he, hb e hi]
    · intro he
      have hi : rightBlock e = p.1 := congrArg Prod.fst he
      rw [hb e hi, he]
  rw [haeq, hbeq]
  exact split_incident_ports leftBlock rightBlock q hne pick hpick hpickcard
    hincident p

/-- Expand an integer grid into ordered exterior edge copies. -/
theorem integer_contacts (q : ℕ) (y : City L → City L → ℝ)
    (hy : SubtourFeasible y)
    (hstep : ∀ i (k : Fin (L i)),
      y ⟨i, k.castSucc⟩ ⟨i, k.succ⟩ = 1)
    (hpref : ∀ i : I, i ≠ ⊤ →
      cutWeight y (TightChain.armUnion (fun i => Fin (L i + 1))
        (univ.filter fun j => j ≤ i)) = 2)
    (hblock : ∀ i, cutWeight y (TightChain.armUnion
      (fun i => Fin (L i + 1)) {i}) = 2)
    (hgrid : ∀ u v, ∃ n : ℕ, (q : ℝ) * y u v = n) :
    ∃ (E : Type) (_ : Fintype E) (a b : E → I × Bool),
      (∀ e, (a e).1 < (b e).1) ∧
      (∀ i, (univ.filter fun e => (a e).1 = i).card =
        if i = ⊥ then 2 * q else if i = ⊤ then 0 else q) ∧
      (∀ i, (univ.filter fun e => (b e).1 = i).card =
        if i = ⊥ then 0 else if i = ⊤ then 2 * q else q) ∧
      (∀ p, (univ.filter fun e => a e = p).card +
        (univ.filter fun e => b e = p).card = q) ∧
      ∀ u v, (q : ℝ) * y u v =
        (∑ e, edgeInd (tip L (a e)) (tip L (b e)) u v) +
          (q : ℝ) * (∑ i, RailFold.pathPart (RailFold.blockPath L i) u v) := by
  by_cases hq : q = 0
  · subst q
    let a : Fin 0 → I × Bool := Fin.elim0
    exact ⟨Fin 0, inferInstance, a, a, by simp, by simp, by simp, by simp, by simp⟩
  choose m hm using hgrid
  have hmsym (u v : City L) : m u v = m v u := by
    apply Nat.cast_injective (R := ℝ)
    rw [← hm, ← hm, hy.symm]
  let E := Σ u : City L, Σ v : City L,
    Fin (if u.1 < v.1 then m u v else 0)
  let left (e : E) : City L := e.1
  let right (e : E) : City L := e.2.1
  have hlr (e : E) : (left e).1 < (right e).1 := by
    have he := e.2.2.isLt
    dsimp only [E, left, right] at he ⊢
    by_cases h : e.1.1 < e.2.1.1
    · exact h
    · simp [h] at he
  have hedge (u v : City L) :
      (∑ e : E, edgeInd (left e) (right e) u v) =
        if u.1 ≠ v.1 then (q : ℝ) * y u v else 0 := by
    dsimp only [E, left, right]
    rw [Fintype.sum_sigma]
    let M (s t : City L) : ℕ := if s.1 < t.1 then m s t else 0
    have hexpand (s : City L) :
        (∑ e : Σ t : City L, Fin (if s.1 < t.1 then m s t else 0),
          edgeInd s e.1 u v) = ∑ t : City L, (M s t : ℝ) * edgeInd s t u v := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun t _ => ?_
      simp [M]
    rw [sum_congr rfl fun s _ => hexpand s]
    change (∑ s, ∑ t, (M s t : ℝ) * edgeInd s t u v) = _
    have hsum : (∑ s, ∑ t, (M s t : ℝ) * edgeInd s t u v) =
        (M u v : ℝ) + M v u := by
      unfold edgeInd
      simp only [mul_add, sum_add_distrib]
      simp [ite_and]
    rw [hsum]
    dsimp only [M]
    by_cases huv : u.1 = v.1
    · simp [huv]
    · rcases lt_trichotomy u.1 v.1 with huvlt | huveq | hvult
      · simp [huv, huvlt, not_lt_of_ge huvlt.le, hm]
      · exact (huv huveq).elim
      · simp [huv, hvult, not_lt_of_ge hvult.le, hm, hmsym]
  have hmpos (e : E) : 0 < m (left e) (right e) := by
    have he : e.2.2.val < m (left e) (right e) := by
      simpa only [E, left, right, if_pos (hlr e)] using e.2.2.isLt
    exact Nat.zero_lt_of_lt he
  have hypos (e : E) : 0 < y (left e) (right e) := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
    have heq := hm (left e) (right e)
    have hmreal : (0 : ℝ) < m (left e) (right e) := by exact_mod_cast hmpos e
    nlinarith
  have hleft (e : E) :
      (left e).2 = 0 ∨ (left e).2 = Fin.last (L (left e).1) :=
    endpoint_of_positive L hy hstep (ne_of_lt (hlr e)) (hypos e)
  have hright (e : E) :
      (right e).2 = 0 ∨ (right e).2 = Fin.last (L (right e).1) := by
    apply endpoint_of_positive L hy hstep (ne_of_gt (hlr e))
    rw [hy.symm]
    exact hypos e
  let source (i : I) := univ.filter fun e : E => (left e).1 = i
  let target (i : I) := univ.filter fun e : E => (right e).1 = i
  have hsource_nat (i : I) :
      (source i).card = ∑ u : Fin (L i + 1),
        ∑ j ∈ univ.filter (fun j => i < j), ∑ v : Fin (L j + 1), m ⟨i, u⟩ ⟨j, v⟩ := by
    dsimp only [source]
    rw [card_filter]
    dsimp only [E, left]
    simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp [ite_and]
    rw [sum_eq_single i]
    · simp [← sum_filter]
    · intro j _ hji
      simp [hji]
    · exact fun hi => (hi (mem_univ i)).elim
  have htarget_nat (j : I) :
      (target j).card = ∑ v : Fin (L j + 1),
        ∑ i ∈ univ.filter (fun i => i < j), ∑ u : Fin (L i + 1), m ⟨i, u⟩ ⟨j, v⟩ := by
    dsimp only [target]
    rw [card_filter]
    dsimp only [E, right]
    simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp [ite_and]
    calc
      (∑ i, ∑ u, ∑ k, ∑ v,
          #(if k = j then (univ : Finset (Fin (if i < k then m ⟨i, u⟩ ⟨k, v⟩ else 0))) else ∅)) =
          ∑ i, ∑ u, ∑ v, if i < j then m ⟨i, u⟩ ⟨j, v⟩ else 0 := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
            rw [sum_eq_single j]
            · simp
            · intro k _ hkj
              simp [hkj]
            · exact fun hj => (hj (mem_univ j)).elim
      _ = ∑ v, ∑ i ∈ univ.filter (fun i => i < j),
          ∑ u, m ⟨i, u⟩ ⟨j, v⟩ := by
            calc
              (∑ i, ∑ u, ∑ v, if i < j then m ⟨i, u⟩ ⟨j, v⟩ else 0) =
                  ∑ i, ∑ v, ∑ u, if i < j then m ⟨i, u⟩ ⟨j, v⟩ else 0 := by
                    refine sum_congr rfl fun i _ => ?_
                    rw [sum_comm]
              _ = ∑ v, ∑ i, ∑ u, if i < j then m ⟨i, u⟩ ⟨j, v⟩ else 0 := by
                    rw [sum_comm]
              _ = _ := by simp [← sum_filter]
  have hquot := quotient_feasible L hy hblock
  have hquot_pref := quotient_prefix L hpref
  have hsource_real (i : I) :
      ((source i).card : ℝ) = (q : ℝ) *
        ∑ j ∈ univ.filter (fun j => i < j), quotient L y i j := by
    rw [hsource_nat]
    push_cast
    simp_rw [← hm]
    rw [sum_comm (s := (univ : Finset (Fin (L i + 1))))
      (t := univ.filter fun j => i < j)]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    simp [quotient, ne_of_lt (mem_filter.mp hj).2, TightChain.bundleMass,
      Finset.mul_sum]
  have htarget_real (j : I) :
      ((target j).card : ℝ) = (q : ℝ) *
        ∑ i ∈ univ.filter (fun i => i < j), quotient L y i j := by
    rw [htarget_nat]
    push_cast
    simp_rw [← hm]
    rw [sum_comm]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    simp [quotient, ne_of_lt (mem_filter.mp hi).2, TightChain.bundleMass,
      Finset.mul_sum]
  have hsource (i : I) : (source i).card =
      if i = ⊥ then 2 * q else if i = ⊤ then 0 else q := by
    have hbt : (⊥ : I) ≠ ⊤ := bot_ne_top
    apply Nat.cast_injective (R := ℝ)
    rw [hsource_real, TightChain.sum_gt_eq hquot hquot_pref]
    by_cases hb : i = ⊥ <;> by_cases ht : i = ⊤ <;>
      simp [hb, ht, hbt, Ne.symm hbt] <;> ring
  have htarget (i : I) : (target i).card =
      if i = ⊤ then 2 * q else if i = ⊥ then 0 else q := by
    have hbt : (⊥ : I) ≠ ⊤ := bot_ne_top
    apply Nat.cast_injective (R := ℝ)
    rw [htarget_real, TightChain.sum_lt_eq hquot hquot_pref]
    by_cases hb : i = ⊥ <;> by_cases ht : i = ⊤ <;>
      simp [hb, ht, hbt, Ne.symm hbt]; ring
  let incident (i : I) := source i ∪ target i
  have hdisjoint (i : I) : Disjoint (source i) (target i) := by
    rw [Finset.disjoint_left]
    intro e hs ht
    have hs' : (left e).1 = i := by simpa [source] using hs
    have ht' : (right e).1 = i := by simpa [target] using ht
    exact (ne_of_lt (hlr e)) (hs'.trans ht'.symm)
  have hincident (i : I) : (incident i).card = 2 * q := by
    rw [show incident i = source i ∪ target i from rfl,
      card_union_of_disjoint (hdisjoint i), hsource, htarget]
    have hbt : (⊥ : I) ≠ ⊤ := bot_ne_top
    by_cases hb : i = ⊥ <;> by_cases ht : i = ⊤ <;>
      simp [hb, ht, hbt, Ne.symm hbt]; omega
  have hpick_exists (i : I) : ∃ s ⊆ incident i, s.card = q := by
    apply Finset.exists_subset_card_eq
    rw [hincident]
    omega
  choose pick hpick hpickcard using hpick_exists
  let leftBit (e : E) : Bool :=
    if L (left e).1 = 0 then decide (e ∉ pick (left e).1)
    else decide ((left e).2 = Fin.last (L (left e).1))
  let rightBit (e : E) : Bool :=
    if L (right e).1 = 0 then decide (e ∉ pick (right e).1)
    else decide ((right e).2 = Fin.last (L (right e).1))
  let a (e : E) : I × Bool := ((left e).1, leftBit e)
  let b (e : E) : I × Bool := ((right e).1, rightBit e)
  have htip_left (e : E) : tip L (a e) = left e := by
    by_cases hL : L (left e).1 = 0
    · have hu : (left e).2 = 0 := by
        apply Fin.eq_of_val_eq
        have hval := (left e).2.isLt
        simp [hL] at hval ⊢
        omega
      ext <;> simp [a, leftBit, tip, hL, hu]
    · dsimp only [a, leftBit]
      rw [if_neg hL]
      exact tip_eq_of_endpoint L (hleft e)
  have htip_right (e : E) : tip L (b e) = right e := by
    by_cases hL : L (right e).1 = 0
    · have hu : (right e).2 = 0 := by
        apply Fin.eq_of_val_eq
        have hval := (right e).2.isLt
        simp [hL] at hval ⊢
        omega
      ext <;> simp [b, rightBit, tip, hL, hu]
    · dsimp only [b, rightBit]
      rw [if_neg hL]
      exact tip_eq_of_endpoint L (hright e)
  have htable (u v : City L) : (q : ℝ) * y u v =
      (∑ e : E, edgeInd (tip L (a e)) (tip L (b e)) u v) +
        (q : ℝ) * (∑ i, RailFold.pathPart (RailFold.blockPath L i) u v) := by
    simp_rw [htip_left, htip_right]
    rw [hedge, sum_pathPart L hy hstep]
    by_cases huv : u.1 = v.1
    · simp [huv]
    · simp [huv]
  have hall_path_tip (p : I × Bool) (hL : 0 < L p.1) :
      (∑ v : City L, ∑ i,
        RailFold.pathPart (RailFold.blockPath L i) (tip L p) v) = 1 := by
    rw [sum_comm, sum_eq_single p.1]
    · exact pathPart_tip_sum L p.1 p.2 hL
    · intro i _ hi
      apply sum_eq_zero
      intro v _
      apply RailFold.path_zero
      rw [RailFold.eq_cities]
      rintro ⟨k, hk⟩
      exact hi (congrArg Sigma.fst hk).symm
    · exact fun hi => (hi (mem_univ p.1)).elim
  have hedge_tip (p : I × Bool) (hL : 0 < L p.1) :
      (∑ v : City L, ∑ e : E,
        edgeInd (tip L (a e)) (tip L (b e)) (tip L p) v) = q := by
    have hsum : (q : ℝ) * 2 =
        (∑ v : City L, ∑ e : E,
          edgeInd (tip L (a e)) (tip L (b e)) (tip L p) v) + (q : ℝ) := by
      calc
        (q : ℝ) * 2 = ∑ v : City L, (q : ℝ) * y (tip L p) v := by
          rw [← Finset.mul_sum, hy.row_sum]
        _ = ∑ v : City L,
            ((∑ e : E, edgeInd (tip L (a e)) (tip L (b e)) (tip L p) v) +
              (q : ℝ) * (∑ i,
                RailFold.pathPart (RailFold.blockPath L i) (tip L p) v)) := by
          apply sum_congr rfl
          intro v _
          exact htable (tip L p) v
        _ = (∑ v : City L, ∑ e : E,
              edgeInd (tip L (a e)) (tip L (b e)) (tip L p) v) +
              (q : ℝ) := by
          rw [sum_add_distrib, ← Finset.mul_sum, hall_path_tip p hL, mul_one]
    linarith
  have hport_nonsingleton (p : I × Bool) (hL : 0 < L p.1) :
      (univ.filter fun e : E => a e = p).card +
        (univ.filter fun e : E => b e = p).card = q := by
    apply Nat.cast_injective (R := ℝ)
    have ha : ((univ.filter fun e : E => a e = p).card : ℝ) =
        ∑ e : E, if a e = p then 1 else 0 := by simp
    have hb : ((univ.filter fun e : E => b e = p).card : ℝ) =
        ∑ e : E, if b e = p then 1 else 0 := by simp
    rw [Nat.cast_add, ha, hb, ← sum_add_distrib, ← hedge_tip p hL, sum_comm]
    apply sum_congr rfl
    intro e _
    rw [FractionalCuts.sum_edgeInd]
    have hae : tip L p = tip L (a e) ↔ a e = p := by
      rw [eq_comm, tip_eq_iff L hL]
    have hbe : tip L p = tip L (b e) ↔ b e = p := by
      rw [eq_comm, tip_eq_iff L hL]
    simp only [hae, hbe]
  refine ⟨E, inferInstance, a, b, ?_, ?_, ?_, ?_, htable⟩
  · intro e
    exact hlr e
  · intro i
    simpa [a, source] using hsource i
  · intro i
    change (target i).card = _
    rw [htarget]
    have hbt : (⊥ : I) ≠ ⊤ := bot_ne_top
    by_cases hb : i = ⊥ <;> by_cases ht : i = ⊤ <;>
      simp [hb, ht, hbt, Ne.symm hbt]
  · intro p
    by_cases hL : L p.1 = 0
    · apply split_incident_ports_of_labels
        (I := I) (E := E) (fun e => (left e).1) (fun e => (right e).1) q
        (fun e => ne_of_lt (hlr e)) pick
        (fun i => by
          change pick i ⊆ incident i
          exact hpick i)
        hpickcard
        (fun i => by
          change (incident i).card = 2 * q
          exact hincident i) a b p
        (fun _ => rfl) (fun _ => rfl)
      · intro e hi
        have hLe : L (left e).1 = 0 := hi ▸ hL
        dsimp only [a, leftBit]
        rw [if_pos hLe]
      · intro e hi
        have hLe : L (right e).1 = 0 := hi ▸ hL
        dsimp only [b, rightBit]
        rw [if_pos hLe]
    · exact hport_nonsingleton p (Nat.pos_of_ne_zero hL)

end
end Spine

#print axioms Spine.integer_contacts
