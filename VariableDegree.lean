import TripleGraphic
import VariableGraph

/-!
# Degree bound for the parity graph

The triple-city graph of the parity construction has maximum degree five.
-/

namespace TripleMetric

open Finset XorExpansion XorTour

noncomputable section

private noncomputable def attached {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (q : Clause n) : Finset (Cell n) := by
  classical
  exact univ.filter fun w ↦ Attach P b w q

private def compatiblePairs (b : Bool) (t : Fin 3) : Finset Pair :=
  (univ : Finset Pair).filter fun p ↦ bit b p t = true

private theorem compatible_card (b : Bool) (t : Fin 3) :
    (compatiblePairs b t).card = 2 := by
  classical
  cases b <;> fin_cases t <;> decide

private theorem attached_card_le_four {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (q : Clause n) : (attached P b q).card ≤ 4 := by
  classical
  rcases q with ⟨i, _ | t⟩
  · let target : Finset (Cell n) :=
      univ.image fun p : Pair ↦ (Sum.inr (i, p), label none)
    have hsub : attached P b (i, none) ⊆ target := by
      intro w hw
      simp only [attached, mem_filter, mem_univ, true_and] at hw
      rcases w with ⟨v | ⟨j, p⟩, k⟩
      · simp [Attach] at hw
      · obtain ⟨rfl, rfl, _⟩ := hw
        exact mem_image.mpr ⟨p, mem_univ _, rfl⟩
    calc
      (attached P b (i, none)).card ≤ target.card := card_le_card hsub
      _ ≤ (univ : Finset Pair).card := card_image_le
      _ = 4 := by simp [Pair]
  · let selectors : Finset (Cell n) :=
      (compatiblePairs (b i) t).image fun p ↦ (Sum.inr (i, p), label (some t))
    let input : Cell n := (Sum.inl (port P i t), i.1)
    let target := insert input selectors
    have hsub : attached P b (i, some t) ⊆ target := by
      intro w hw
      simp only [attached, mem_filter, mem_univ, true_and] at hw
      rcases w with ⟨v | ⟨j, p⟩, k⟩
      · obtain ⟨s, hs, hv, hk⟩ := hw
        have hst : s = t := Option.some.inj hs.symm
        subst s
        change k = i.1 at hk
        subst k
        simp [target, input, hv]
      · obtain ⟨rfl, rfl, hp⟩ := hw
        apply mem_insert_of_mem
        exact mem_image.mpr ⟨p, by simpa [compatiblePairs, compatible] using hp, rfl⟩
    have hselectors : selectors.card ≤ 2 := by
      calc
        selectors.card ≤ (compatiblePairs (b i) t).card := card_image_le
        _ = 2 := compatible_card _ _
    calc
      (attached P b (i, some t)).card ≤ target.card := card_le_card hsub
      _ ≤ selectors.card + 1 := card_insert_le input selectors
      _ ≤ 2 + 1 := Nat.add_le_add_right hselectors 1
      _ ≤ 4 := by omega

private noncomputable def arcOut {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (x : Node n) : Finset (Node n) := by
  classical
  exact univ.filter fun y ↦ Arc P b x y

private noncomputable def arcIn {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (x : Node n) : Finset (Node n) := by
  classical
  exact univ.filter fun y ↦ Arc P b y x

private theorem clause_out {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (q : Clause n) (y : Node n) :
    Arc P b (Node.clause q) y ↔ ∃ w, y = Node.right w ∧ Attach P b w q := by
  cases y with
  | terminal => simp [Arc]
  | left => simp [Arc]
  | right => simp [Arc]
  | clause => simp [Arc]
  | guardNode v k =>
      rw [guard_in]
      rcases prev_kind v k with hp | ⟨j, _, hp⟩ <;>
        rcases post_kind v k with hs | ⟨j, _, hs⟩ <;> simp [hp, hs]

private theorem clause_in {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (q : Clause n) (y : Node n) :
    Arc P b y (Node.clause q) ↔ ∃ w, y = Node.left w ∧ Attach P b w q := by
  cases y with
  | terminal => simp [Arc]
  | left => simp [Arc]
  | right => simp [Arc]
  | clause => simp [Arc]
  | guardNode v k =>
      rw [guard_out]
      rcases prev_kind v k with hp | ⟨j, _, hp⟩ <;>
        rcases post_kind v k with hs | ⟨j, _, hs⟩ <;> simp [hp, hs]

private theorem clause_out_card {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (q : Clause n) : (arcOut P b (Node.clause q)).card ≤ 4 := by
  classical
  let target := (attached P b q).image Node.right
  have hsub : arcOut P b (Node.clause q) ⊆ target := by
    intro y hy
    simp only [arcOut, mem_filter, mem_univ, true_and] at hy
    obtain ⟨w, rfl, hw⟩ := (clause_out P b q y).mp hy
    exact mem_image.mpr ⟨w, by simpa [attached] using hw, rfl⟩
  calc
    (arcOut P b (Node.clause q)).card ≤ target.card := card_le_card hsub
    _ ≤ (attached P b q).card := card_image_le
    _ ≤ 4 := attached_card_le_four P b q

private theorem clause_in_card {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (q : Clause n) : (arcIn P b (Node.clause q)).card ≤ 4 := by
  classical
  let target := (attached P b q).image Node.left
  have hsub : arcIn P b (Node.clause q) ⊆ target := by
    intro y hy
    simp only [arcIn, mem_filter, mem_univ, true_and] at hy
    obtain ⟨w, rfl, hw⟩ := (clause_in P b q y).mp hy
    exact mem_image.mpr ⟨w, by simpa [attached] using hw, rfl⟩
  calc
    (arcIn P b (Node.clause q)).card ≤ target.card := card_le_card hsub
    _ ≤ (attached P b q).card := card_image_le
    _ ≤ 4 := attached_card_le_four P b q

private noncomputable def guardSlots {n : ℕ} (x : Node n) :
    Finset (Block n × Fin 17) := by
  classical
  exact univ.filter fun p ↦ x = prev p.1 p.2 ∨ x = post p.1 p.2

private theorem prev_injective {n : ℕ} {v w : Block n} {k l : Fin 17}
    (h : prev v k = prev w l) : (v, k) = (w, l) := by
  cases k using Fin.cases with
  | zero =>
      cases l using Fin.cases with
      | zero => simpa [prev] using h
      | succ j => simp [prev] at h
  | succ i =>
      cases l using Fin.cases with
      | zero => simp [prev] at h
      | succ j => simpa [prev] using h

private theorem post_injective {n : ℕ} {v w : Block n} {k l : Fin 17}
    (h : post v k = post w l) : (v, k) = (w, l) := by
  cases k using Fin.lastCases with
  | last =>
      cases l using Fin.lastCases with
      | last =>
          rw [post_last, post_last] at h
          simpa using h
      | cast j =>
          rw [post_last, post_cast] at h
          simp at h
  | cast i =>
      cases l using Fin.lastCases with
      | last =>
          rw [post_cast, post_last] at h
          simp at h
      | cast j =>
          rw [post_cast, post_cast] at h
          simpa using h

private theorem prev_ne_post_any {n : ℕ} (v w : Block n) (k l : Fin 17) :
    prev v k ≠ post w l := by
  cases k using Fin.cases with
  | zero =>
      cases l using Fin.lastCases with
      | last =>
          change Node.terminal v false ≠ Node.terminal w true
          simp
      | cast j => simp [prev, post_cast]
  | succ i =>
      cases l using Fin.lastCases with
      | last =>
          change Node.right (v, i) ≠ Node.terminal w true
          simp
      | cast j => simp [prev, post_cast]

private theorem guard_slot_unique {n : ℕ} {x : Node n} {v w : Block n} {k l : Fin 17}
    (hvk : x = prev v k ∨ x = post v k) (hwl : x = prev w l ∨ x = post w l) :
    (v, k) = (w, l) := by
  rcases hvk with hvk | hvk <;> rcases hwl with hwl | hwl
  · exact prev_injective (hvk.symm.trans hwl)
  · exact False.elim (prev_ne_post_any v w k l (hvk.symm.trans hwl))
  · exact False.elim (prev_ne_post_any w v l k (hwl.symm.trans hvk))
  · exact post_injective (hvk.symm.trans hwl)

private theorem guardSlots_card_le_one {n : ℕ} (x : Node n) :
    (guardSlots x).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  simp only [guardSlots, mem_filter, mem_univ, true_and] at ha hb
  exact guard_slot_unique ha hb

private theorem guard_out_card {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (v : Block n) (k : Fin 17) : (arcOut P b (Node.guardNode v k)).card ≤ 2 := by
  classical
  have hsub : arcOut P b (Node.guardNode v k) ⊆ {prev v k, post v k} := by
    intro y hy
    simp only [arcOut, mem_filter, mem_univ, true_and] at hy
    rw [guard_out] at hy
    simpa using hy
  exact (card_le_card hsub).trans Finset.card_le_two

private theorem guard_in_card {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (v : Block n) (k : Fin 17) : (arcIn P b (Node.guardNode v k)).card ≤ 2 := by
  classical
  have hsub : arcIn P b (Node.guardNode v k) ⊆ {prev v k, post v k} := by
    intro y hy
    simp only [arcIn, mem_filter, mem_univ, true_and] at hy
    rw [guard_in] at hy
    simpa using hy
  exact (card_le_card hsub).trans Finset.card_le_two

private noncomputable def cellClauses {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (w : Cell n) : Finset (Clause n) := by
  classical
  exact univ.filter fun q ↦ Attach P b w q

private theorem cellClauses_card_le_one {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (w : Cell n) : (cellClauses P b w).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro q r hq hr
  simp only [cellClauses, mem_filter, mem_univ, true_and] at hq hr
  exact unique_attach P b hq hr

private noncomputable def guardTargets {n : ℕ} (x : Node n) : Finset (Node n) := by
  classical
  exact (guardSlots x).image fun p ↦ Node.guardNode p.1 p.2

private theorem guardTargets_card_le_one {n : ℕ} (x : Node n) :
    (guardTargets x).card ≤ 1 :=
  card_image_le.trans (guardSlots_card_le_one x)

private theorem guard_mem_of_out {n : ℕ} {P : Ports n} {b : Eqn n → Bool}
    {x : Node n} {v : Block n} {k : Fin 17} (h : Arc P b x (Node.guardNode v k)) :
    Node.guardNode v k ∈ guardTargets x := by
  classical
  apply mem_image.mpr
  refine ⟨(v, k), ?_, rfl⟩
  simp only [guardSlots, mem_filter, mem_univ, true_and]
  exact (guard_in P b v k x).mp h

private theorem guard_mem_of_in {n : ℕ} {P : Ports n} {b : Eqn n → Bool}
    {x : Node n} {v : Block n} {k : Fin 17} (h : Arc P b (Node.guardNode v k) x) :
    Node.guardNode v k ∈ guardTargets x := by
  classical
  apply mem_image.mpr
  refine ⟨(v, k), ?_, rfl⟩
  simp only [guardSlots, mem_filter, mem_univ, true_and]
  exact (guard_out P b v k x).mp h

private noncomputable def nextBlocks {n : ℕ} (v : Block n) : Finset (Block n) := by
  classical
  exact univ.filter fun w ↦ adjacent v w

private noncomputable def prevBlocks {n : ℕ} (v : Block n) : Finset (Block n) := by
  classical
  exact univ.filter fun w ↦ adjacent w v

private theorem nextBlocks_card_le_one {n : ℕ} (v : Block n) :
    (nextBlocks v).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a c ha hc
  simp only [nextBlocks, mem_filter, mem_univ, true_and, adjacent] at ha hc
  apply (Fintype.equivFin (Block n)).injective
  apply Fin.ext
  change blockNo a = blockNo c
  have haBound : blockNo a < Fintype.card (Block n) := (Fintype.equivFin _ a).isLt
  have hcBound : blockNo c < Fintype.card (Block n) := (Fintype.equivFin _ c).isLt
  rcases ha with ha | ha <;> rcases hc with hc | hc <;> omega

private theorem prevBlocks_card_le_one {n : ℕ} (v : Block n) :
    (prevBlocks v).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a c ha hc
  simp only [prevBlocks, mem_filter, mem_univ, true_and, adjacent] at ha hc
  apply (Fintype.equivFin (Block n)).injective
  apply Fin.ext
  change blockNo a = blockNo c
  have hvBound : blockNo v < Fintype.card (Block n) := (Fintype.equivFin _ v).isLt
  rcases ha with ha | ha <;> rcases hc with hc | hc <;> omega

private noncomputable def terminalTargets {n : ℕ} (S : Finset (Block n)) :
    Finset (Node n) := by
  classical
  exact (S ×ˢ (univ : Finset Bool)).image fun p ↦ Node.terminal p.1 p.2

private theorem terminalTargets_card_le_two {n : ℕ} {S : Finset (Block n)}
    (hS : S.card ≤ 1) : (terminalTargets S).card ≤ 2 := by
  calc
    (terminalTargets S).card ≤ (S ×ˢ (univ : Finset Bool)).card := card_image_le
    _ = S.card * 2 := by simp
    _ ≤ 2 := by omega

private theorem right_out_card {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (w : Cell n) : (arcOut P b (Node.right w)).card ≤ 2 := by
  classical
  let target := guardTargets (Node.right w) ∪ {Node.left w}
  have hsub : arcOut P b (Node.right w) ⊆ target := by
    intro y hy
    simp only [arcOut, mem_filter, mem_univ, true_and] at hy
    cases y with
    | guardNode v k => exact mem_union_left _ (guard_mem_of_out hy)
    | left u =>
        apply mem_union_right
        simp [Arc] at hy ⊢
        exact hy.symm
    | terminal => simp [Arc] at hy
    | right => simp [Arc] at hy
    | clause => simp [Arc] at hy
  calc
    (arcOut P b (Node.right w)).card ≤ target.card := card_le_card hsub
    _ ≤ (guardTargets (Node.right w)).card + 1 := by
      simpa using card_union_le (guardTargets (Node.right w)) {Node.left w}
    _ ≤ 2 := by
      have := guardTargets_card_le_one (Node.right w)
      omega

private theorem left_in_card {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (w : Cell n) : (arcIn P b (Node.left w)).card ≤ 2 := by
  classical
  let target := guardTargets (Node.left w) ∪ {Node.right w}
  have hsub : arcIn P b (Node.left w) ⊆ target := by
    intro y hy
    simp only [arcIn, mem_filter, mem_univ, true_and] at hy
    cases y with
    | guardNode v k => exact mem_union_left _ (guard_mem_of_in hy)
    | right u =>
        apply mem_union_right
        simp [Arc] at hy ⊢
        exact hy
    | terminal => simp [Arc] at hy
    | left => simp [Arc] at hy
    | clause => simp [Arc] at hy
  calc
    (arcIn P b (Node.left w)).card ≤ target.card := card_le_card hsub
    _ ≤ (guardTargets (Node.left w)).card + 1 := by
      simpa using card_union_le (guardTargets (Node.left w)) {Node.right w}
    _ ≤ 2 := by
      have := guardTargets_card_le_one (Node.left w)
      omega

private theorem left_out_card {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (w : Cell n) : (arcOut P b (Node.left w)).card ≤ 3 := by
  classical
  let clauses := (cellClauses P b w).image Node.clause
  let target := guardTargets (Node.left w) ∪ ({Node.right w} ∪ clauses)
  have hsub : arcOut P b (Node.left w) ⊆ target := by
    intro y hy
    simp only [arcOut, mem_filter, mem_univ, true_and] at hy
    cases y with
    | guardNode v k => exact mem_union_left _ (guard_mem_of_out hy)
    | right u =>
        apply mem_union_right
        apply mem_union_left
        simp [Arc] at hy ⊢
        exact hy.1.symm
    | clause q =>
        apply mem_union_right
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨q, ?_, rfl⟩
        simpa [cellClauses] using hy
    | terminal => simp [Arc] at hy
    | left => simp [Arc] at hy
  have hclauses : clauses.card ≤ 1 :=
    card_image_le.trans (cellClauses_card_le_one P b w)
  calc
    (arcOut P b (Node.left w)).card ≤ target.card := card_le_card hsub
    _ ≤ (guardTargets (Node.left w)).card + ({Node.right w} ∪ clauses).card :=
      card_union_le _ _
    _ ≤ (guardTargets (Node.left w)).card + (1 + clauses.card) := by
      gcongr
      simpa using card_union_le ({Node.right w} : Finset (Node n)) clauses
    _ ≤ 3 := by
      have hguard := guardTargets_card_le_one (Node.left w)
      omega

private theorem right_in_card {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (w : Cell n) : (arcIn P b (Node.right w)).card ≤ 3 := by
  classical
  let clauses := (cellClauses P b w).image Node.clause
  let target := guardTargets (Node.right w) ∪ ({Node.left w} ∪ clauses)
  have hsub : arcIn P b (Node.right w) ⊆ target := by
    intro y hy
    simp only [arcIn, mem_filter, mem_univ, true_and] at hy
    cases y with
    | guardNode v k => exact mem_union_left _ (guard_mem_of_in hy)
    | left u =>
        apply mem_union_right
        apply mem_union_left
        simp [Arc] at hy ⊢
        exact hy.1
    | clause q =>
        apply mem_union_right
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨q, ?_, rfl⟩
        simpa [cellClauses] using hy
    | terminal => simp [Arc] at hy
    | right => simp [Arc] at hy
  have hclauses : clauses.card ≤ 1 :=
    card_image_le.trans (cellClauses_card_le_one P b w)
  calc
    (arcIn P b (Node.right w)).card ≤ target.card := card_le_card hsub
    _ ≤ (guardTargets (Node.right w)).card + ({Node.left w} ∪ clauses).card :=
      card_union_le _ _
    _ ≤ (guardTargets (Node.right w)).card + (1 + clauses.card) := by
      gcongr
      simpa using card_union_le ({Node.left w} : Finset (Node n)) clauses
    _ ≤ 3 := by
      have hguard := guardTargets_card_le_one (Node.right w)
      omega

private theorem terminal_out_card {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (v : Block n) (s : Bool) : (arcOut P b (Node.terminal v s)).card ≤ 3 := by
  classical
  let terminals := terminalTargets (nextBlocks v)
  let target := guardTargets (Node.terminal v s) ∪ terminals
  have hsub : arcOut P b (Node.terminal v s) ⊆ target := by
    intro y hy
    simp only [arcOut, mem_filter, mem_univ, true_and] at hy
    cases y with
    | guardNode w k => exact mem_union_left _ (guard_mem_of_out hy)
    | terminal w t =>
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨(w, t), ?_, rfl⟩
        apply mem_product.mpr
        refine ⟨?_, mem_univ _⟩
        simpa [nextBlocks] using hy
    | left => simp [Arc] at hy
    | right => simp [Arc] at hy
    | clause => simp [Arc] at hy
  calc
    (arcOut P b (Node.terminal v s)).card ≤ target.card := card_le_card hsub
    _ ≤ (guardTargets (Node.terminal v s)).card + terminals.card := card_union_le _ _
    _ ≤ 3 := by
      have hg := guardTargets_card_le_one (Node.terminal v s)
      have ht : terminals.card ≤ 2 := by
        simpa [terminals] using terminalTargets_card_le_two (nextBlocks_card_le_one v)
      omega

private theorem terminal_in_card {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (v : Block n) (s : Bool) : (arcIn P b (Node.terminal v s)).card ≤ 3 := by
  classical
  let terminals := terminalTargets (prevBlocks v)
  let target := guardTargets (Node.terminal v s) ∪ terminals
  have hsub : arcIn P b (Node.terminal v s) ⊆ target := by
    intro y hy
    simp only [arcIn, mem_filter, mem_univ, true_and] at hy
    cases y with
    | guardNode w k => exact mem_union_left _ (guard_mem_of_in hy)
    | terminal w t =>
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨(w, t), ?_, rfl⟩
        apply mem_product.mpr
        refine ⟨?_, mem_univ _⟩
        simpa [prevBlocks] using hy
    | left => simp [Arc] at hy
    | right => simp [Arc] at hy
    | clause => simp [Arc] at hy
  calc
    (arcIn P b (Node.terminal v s)).card ≤ target.card := card_le_card hsub
    _ ≤ (guardTargets (Node.terminal v s)).card + terminals.card := card_union_le _ _
    _ ≤ 3 := by
      have hg := guardTargets_card_le_one (Node.terminal v s)
      have ht : terminals.card ≤ 2 := by
        simpa [terminals] using terminalTargets_card_le_two (prevBlocks_card_le_one v)
      omega

private theorem arcOut_card_le_four {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (x : Node n) : (arcOut P b x).card ≤ 4 := by
  cases x with
  | terminal v s => exact (terminal_out_card P b v s).trans (by omega)
  | guardNode v k => exact (guard_out_card P b v k).trans (by omega)
  | left w => exact (left_out_card P b w).trans (by omega)
  | right w => exact (right_out_card P b w).trans (by omega)
  | clause q => exact clause_out_card P b q

private theorem arcIn_card_le_four {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (x : Node n) : (arcIn P b x).card ≤ 4 := by
  cases x with
  | terminal v s => exact (terminal_in_card P b v s).trans (by omega)
  | guardNode v k => exact (guard_in_card P b v k).trans (by omega)
  | left w => exact (left_in_card P b w).trans (by omega)
  | right w => exact (right_in_card P b w).trans (by omega)
  | clause q => exact clause_in_card P b q

private theorem unit_zero {W : Type*} {A : W → W → Prop} {u : W}
    {x : City W} (h : unit A (u, 0) x) :
    x = (u, 1) ∨ ∃ v, x = (v, 2) ∧ A v u := by
  rcases x with ⟨v, i⟩
  fin_cases i <;> simp [unit, internal, directed] at h ⊢ <;> aesop

private theorem unit_one {W : Type*} {A : W → W → Prop} {u : W}
    {x : City W} (h : unit A (u, 1) x) : x = (u, 0) ∨ x = (u, 2) := by
  rcases x with ⟨v, i⟩
  fin_cases i <;> simp [unit, internal, directed] at h ⊢ <;> aesop

private theorem unit_two {W : Type*} {A : W → W → Prop} {u : W}
    {x : City W} (h : unit A (u, 2) x) :
    x = (u, 1) ∨ ∃ v, x = (v, 0) ∧ A u v := by
  rcases x with ⟨v, i⟩
  fin_cases i <;> simp [unit, internal, directed] at h ⊢ <;> aesop

noncomputable local instance variableNeighborFintype {n : ℕ} (P : Ports n)
    (b : Eqn n → Bool) (x : City (Node n)) :
    Fintype ↑((graph (Arc P b)).neighborSet x) := Fintype.ofFinite _

/-- Each vertex in the triple parity graph has degree at most five. -/
theorem variable_graph_degree {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (x : City (Node n)) : (graph (Arc P b)).degree x ≤ 5 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases x with ⟨u, i⟩
  fin_cases i
  · let ports := (arcIn P b u).image fun v ↦ (v, (2 : Fin 3))
    let target := insert (u, (1 : Fin 3)) ports
    have hsub : (graph (Arc P b)).neighborFinset (u, 0) ⊆ target := by
      intro y hy
      have hu := unit_zero ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
      rcases hu with rfl | ⟨v, rfl, hv⟩
      · exact mem_insert_self (u, (1 : Fin 3)) ports
      · apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨v, ?_, rfl⟩
        simpa [arcIn] using hv
    calc
      ((graph (Arc P b)).neighborFinset (u, 0)).card ≤ target.card := card_le_card hsub
      _ ≤ ports.card + 1 := card_insert_le _ _
      _ ≤ (arcIn P b u).card + 1 := Nat.add_le_add_right card_image_le 1
      _ ≤ 5 := by
        have ha := arcIn_card_le_four P b u
        omega
  · have hsub : (graph (Arc P b)).neighborFinset (u, 1) ⊆ {(u, 0), (u, 2)} := by
      intro y hy
      have hu := unit_one ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
      simpa using hu
    exact (card_le_card hsub).trans Finset.card_le_two |>.trans (by omega)
  · let ports := (arcOut P b u).image fun v ↦ (v, (0 : Fin 3))
    let target := insert (u, (1 : Fin 3)) ports
    have hsub : (graph (Arc P b)).neighborFinset (u, 2) ⊆ target := by
      intro y hy
      have hu := unit_two ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
      rcases hu with rfl | ⟨v, rfl, hv⟩
      · exact mem_insert_self (u, (1 : Fin 3)) ports
      · apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨v, ?_, rfl⟩
        simpa [arcOut] using hv
    calc
      ((graph (Arc P b)).neighborFinset (u, 2)).card ≤ target.card := card_le_card hsub
      _ ≤ ports.card + 1 := card_insert_le _ _
      _ ≤ (arcOut P b u).card + 1 := Nat.add_le_add_right card_image_le 1
      _ ≤ 5 := by
        have ha := arcOut_card_le_four P b u
        omega

#print axioms attached_card_le_four
#print axioms variable_graph_degree

end

end TripleMetric
