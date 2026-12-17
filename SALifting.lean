import StandardSA

/-!
Canonical Sherali–Adams moments extend to ordered symmetric TSP moments.
-/

namespace SALifting

open Finset LiteralLifting LiftedSubtour StandardSA

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Convert an ordered nonloop pair to its canonical edge. -/
def canonical (p : V × V) : Option (Edge V) :=
  if h : p.1 < p.2 then some ⟨p,h⟩
  else if h' : p.2 < p.1 then some ⟨(p.2,p.1),h'⟩
  else none

/-- Convert a set of ordered pairs to canonical edges. -/
def canonicalSet (S : Finset (V × V)) : Finset (Edge V) :=
  S.biUnion fun p => match canonical p with
    | none => ∅
    | some e => {e}

/-- A set contains no loop pair. -/
def LoopFree (S : Finset (V × V)) : Prop :=
  ∀ p ∈ S, p.1 ≠ p.2

local instance loopFreeDecidable (S : Finset (V × V)) : Decidable (LoopFree S) :=
  Classical.propDecidable _

/-- Extend canonical moments to ordered pairs. -/
def orderedMoment (y : Finset (Edge V) → ℝ) (S : Finset (V × V)) : ℝ :=
  by
    classical
    exact if LoopFree S then y (canonicalSet S) else 0

/-- Normalize a list of negative ordered literals. -/
def canonicalList (N : List (V × V)) : List (Edge V) :=
  (N.filterMap canonical).dedup

omit [Fintype V] in
theorem canonical_swap (i j : V) : canonical (j,i) = canonical (i,j) := by
  by_cases hij : i < j
  · simp [canonical,hij,hij.asymm]
  · by_cases hji : j < i
    · simp [canonical,hij,hji,hji.asymm]
    · simp [canonical,hij,hji]

omit [Fintype V] in
theorem canonical_loop (i : V) : canonical (i,i) = none := by
  simp [canonical]

omit [Fintype V] in
theorem canonical_ne {i j : V} (hij : i ≠ j) : ∃ e, canonical (i,j) = some e := by
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨⟨(i,j),h⟩,by simp [canonical,h,h.ne']⟩
  · exact (hij h).elim
  · exact ⟨⟨(j,i),h⟩,by simp [canonical,h,h.asymm]⟩

omit [Fintype V] in
theorem loopFree_insert_iff {p : V × V} {S : Finset (V × V)} :
    LoopFree (insert p S) ↔ p.1 ≠ p.2 ∧ LoopFree S := by
  constructor
  · intro h
    exact ⟨h p (mem_insert_self p S),fun q hq => h q (mem_insert_of_mem hq)⟩
  · rintro ⟨hp,hS⟩ q hq
    simp only [mem_insert] at hq
    rcases hq with rfl | hq
    · exact hp
    · exact hS q hq

omit [Fintype V] in
theorem canonicalSet_insert_some {p : V × V} {e : Edge V}
    (hp : canonical p = some e) (S : Finset (V × V)) :
    canonicalSet (insert p S) = insert e (canonicalSet S) := by
  rw [canonicalSet,biUnion_insert]
  simp only [hp]
  ext f
  simp [canonicalSet]

omit [Fintype V] in
theorem canonicalSet_card_le (S : Finset (V × V)) :
    (canonicalSet S).card ≤ S.card := by
  induction S using Finset.induction with
  | empty => simp [canonicalSet]
  | @insert p S hp ih =>
      cases h : canonical p with
      | none =>
          have hle := ih.trans (Nat.le_succ S.card)
          simpa [canonicalSet,h,hp] using hle
      | some e =>
          rw [canonicalSet_insert_some h,card_insert_of_not_mem hp]
          exact (card_insert_le e (canonicalSet S)).trans (Nat.add_le_add_right ih 1)

omit [Fintype V] in
theorem canonical_some_ne {p : V × V} {e : Edge V} (hp : canonical p = some e) :
    p.1 ≠ p.2 := by
  intro heq
  rcases p with ⟨i,j⟩
  simp only at heq hp
  subst j
  rw [canonical_loop] at hp
  exact Option.noConfusion hp

omit [Fintype V] in
theorem orderedMoment_insert_some (y : Finset (Edge V) → ℝ)
    {p : V × V} {e : Edge V} (hp : canonical p = some e) (S : Finset (V × V)) :
    orderedMoment y (insert p S) =
      if LoopFree S then y (insert e (canonicalSet S)) else 0 := by
  have hne := canonical_some_ne hp
  by_cases hS : LoopFree S
  · rw [orderedMoment,if_pos (loopFree_insert_iff.mpr ⟨hne,hS⟩),
      canonicalSet_insert_some hp,if_pos hS]
  · rw [orderedMoment,if_neg,if_neg hS]
    exact fun h => hS (loopFree_insert_iff.mp h).2

omit [Fintype V] in
theorem orderedMoment_insert_none (y : Finset (Edge V) → ℝ)
    {p : V × V} (hp : canonical p = none) (S : Finset (V × V)) :
    orderedMoment y (insert p S) = 0 := by
  have heq : p.1 = p.2 := by
    by_contra hne
    obtain ⟨e,he⟩ := canonical_ne hne
    rw [hp] at he
    exact Option.noConfusion he
  rw [orderedMoment,if_neg]
  intro h
  exact (h p (mem_insert_self p S)) heq

omit [Fintype V] in
private theorem eval_orderedMoment_filterMap (y : Finset (Edge V) → ℝ)
    (S : Finset (V × V)) (N : List (V × V)) :
    eval (orderedMoment y) S N =
      if LoopFree S then eval y (canonicalSet S) (N.filterMap canonical) else 0 := by
  induction N generalizing S with
  | nil => simp [eval,orderedMoment]
  | cons p N ih =>
      simp only [eval,List.filterMap_cons]
      cases hp : canonical p with
      | none =>
          rw [ih S,ih (insert p S)]
          have heq : p.1 = p.2 := by
            by_contra hne
            obtain ⟨e,he⟩ := canonical_ne hne
            rw [hp] at he
            exact Option.noConfusion he
          have hnot : ¬ LoopFree (insert p S) := by
            intro h
            exact (h p (mem_insert_self p S)) heq
          rw [if_neg hnot]
          by_cases hS : LoopFree S
          · simp [hS,hp]
          · simp [hS]
      | some e =>
          have hne := canonical_some_ne hp
          rw [ih S,ih (insert p S)]
          by_cases hS : LoopFree S
          · rw [if_pos hS,if_pos (loopFree_insert_iff.mpr ⟨hne,hS⟩),
              canonicalSet_insert_some hp]
            simp [hS,hp,eval]
          · rw [if_neg hS,if_neg]
            · simp [hS,hp]
            · exact fun h => hS (loopFree_insert_iff.mp h).2

omit [Fintype V] in
private theorem eval_cons_comm (F : Finset (Edge V) → ℝ) (S : Finset (Edge V))
    (e f : Edge V) (N : List (Edge V)) :
    eval F S (e :: f :: N) = eval F S (f :: e :: N) := by
  simp only [eval]
  rw [insert_comm]
  ring

omit [Fintype V] in
private theorem eval_cons_of_mem (F : Finset (Edge V) → ℝ) (S : Finset (Edge V))
    (e : Edge V) {N : List (Edge V)} (he : e ∈ N) :
    eval F S (e :: N) = eval F S N := by
  induction N generalizing S with
  | nil => simp at he
  | cons f N ih =>
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · simp only [eval,insert_idem,sub_self,sub_zero]
      · rw [eval_cons_comm F S e f N]
        have h1 := ih S he
        have h2 := ih (insert f S) he
        simp only [eval] at h1 h2 ⊢
        linarith

omit [Fintype V] in
private theorem eval_dedup (F : Finset (Edge V) → ℝ) (S : Finset (Edge V))
    (N : List (Edge V)) : eval F S N.dedup = eval F S N := by
  induction N generalizing S with
  | nil => rfl
  | cons e N ih =>
      by_cases he : e ∈ N
      · rw [List.dedup_cons_of_mem he,ih,eval_cons_of_mem F S e he]
      · rw [List.dedup_cons_of_not_mem he]
        simp only [eval,ih]

omit [Fintype V] in
/-- Ordered signed tests equal normalized canonical tests. -/
theorem eval_orderedMoment (y : Finset (Edge V) → ℝ)
    (S : Finset (V × V)) (N : List (V × V)) :
    eval (orderedMoment y) S N =
      if LoopFree S then eval y (canonicalSet S) (canonicalList N) else 0 := by
  rw [eval_orderedMoment_filterMap]
  by_cases hS : LoopFree S
  · rw [if_pos hS,if_pos hS,canonicalList,eval_dedup]
  · simp [hS]

omit [Fintype V] in
theorem eval_insert_orderedMoment (y : Finset (Edge V) → ℝ)
    {S : Finset (V × V)} (hS : LoopFree S) (N : List (V × V)) (i j : V) :
    eval (orderedMoment y) (insert (i,j) S) N =
      value y (canonicalSet S) (canonicalList N) i j := by
  rw [eval_orderedMoment]
  by_cases hij : i < j
  · have hne : i ≠ j := hij.ne
    have hc : canonical (i,j) = some ⟨(i,j),hij⟩ := by
      simp [canonical,hij,hij.asymm]
    rw [if_pos (loopFree_insert_iff.mpr ⟨hne,hS⟩),
      canonicalSet_insert_some hc,value,dif_pos hij]
  · by_cases hji : j < i
    · have hne : i ≠ j := hji.ne'
      have hc : canonical (i,j) = some ⟨(j,i),hji⟩ := by
        simp [canonical,hij,hji,hji.asymm]
      rw [if_pos (loopFree_insert_iff.mpr ⟨hne,hS⟩),
        canonicalSet_insert_some hc,value,dif_neg hij,dif_pos hji]
    · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      rw [if_neg,value,dif_neg (lt_irrefl i),dif_neg (lt_irrefl i)]
      exact fun h => (h (i,i) (mem_insert_self (i,i) S)) rfl

omit [Fintype V] in
theorem value_swap (y : Finset (Edge V) → ℝ) (S : Finset (Edge V))
    (N : List (Edge V)) (i j : V) : value y S N i j = value y S N j i := by
  by_cases hij : i < j
  · rw [value,dif_pos hij,value,dif_neg hij.asymm,dif_pos hij]
  · by_cases hji : j < i
    · rw [value,dif_neg hij,dif_pos hji,value,dif_pos hji]
    · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      rfl

omit [Fintype V] in
private theorem eval_zero_of_pos_neg (F : Finset (Edge V) → ℝ)
    {S : Finset (Edge V)} {N : List (Edge V)} {e : Edge V}
    (heS : e ∈ S) (heN : e ∈ N) : eval F S N = 0 := by
  induction N generalizing S with
  | nil => simp at heN
  | cons f N ih =>
      simp only [List.mem_cons] at heN
      rcases heN with rfl | heN
      · simp only [eval,insert_eq_of_mem heS,sub_self]
      · rw [eval,ih heS heN,ih (mem_insert_of_mem heS) heN,sub_self]

omit [Fintype V] in
private theorem value_zero_of_pos_neg (y : Finset (Edge V) → ℝ)
    {S : Finset (Edge V)} {N : List (Edge V)} {e : Edge V}
    (heS : e ∈ S) (heN : e ∈ N) (i j : V) : value y S N i j = 0 := by
  by_cases hij : i < j
  · rw [value,dif_pos hij]
    exact eval_zero_of_pos_neg y (mem_insert_of_mem heS) heN
  · by_cases hji : j < i
    · rw [value,dif_neg hij,dif_pos hji]
      exact eval_zero_of_pos_neg y (mem_insert_of_mem heS) heN
    · rw [value,dif_neg hij,dif_neg hji]

omit [Fintype V] in
private theorem canonicalList_nodup (N : List (V × V)) : (canonicalList N).Nodup := by
  exact List.nodup_dedup _

omit [Fintype V] in
private theorem canonicalList_length_le (N : List (V × V)) :
    (canonicalList N).length ≤ N.length := by
  unfold canonicalList
  exact (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)

/-- Each standard witness extends to an ordered signed witness. -/
theorem to_signed {t : ℕ} {y : Finset (Edge V) → ℝ} (h : Feasible t y) :
    Signed t (orderedMoment y) where
  normalized := by simp [orderedMoment,LoopFree,canonicalSet,h.normalized]
  tests S N hbudget := by
    by_cases hS : LoopFree S
    · let A := canonicalSet S
      let K := canonicalList N
      have hq : eval (orderedMoment y) S N = eval y A K := by
        rw [eval_orderedMoment,if_pos hS]
      have hx (i j : V) : eval (orderedMoment y) (insert (i,j) S) N =
          value y A K i j := eval_insert_orderedMoment y hS N i j
      by_cases hdisj : A ∩ K.toFinset = ∅
      · have hKnodup : K.Nodup := canonicalList_nodup N
        have hsmallA : A.card ≤ S.card := canonicalSet_card_le S
        have hsmallK : K.length ≤ N.length := canonicalList_length_le N
        have hcanonicalBudget : A.card + K.length ≤ t := by omega
        have hq0 : 0 ≤ eval y A K :=
          h.test_nonneg A K hdisj hKnodup hcanonicalBudget
        have hv0 (i j : V) : 0 ≤ value y A K i j := by
          by_cases hij : i < j
          · rw [value,dif_pos hij]
            exact h.box_nonneg A K hdisj hKnodup hcanonicalBudget ⟨(i,j),hij⟩
          · by_cases hji : j < i
            · rw [value,dif_neg hij,dif_pos hji]
              exact h.box_nonneg A K hdisj hKnodup hcanonicalBudget ⟨(j,i),hji⟩
            · simp [value,hij,hji]
        have hvq (i j : V) : value y A K i j ≤ eval y A K := by
          by_cases hij : i < j
          · rw [value,dif_pos hij]
            exact h.box_le A K hdisj hKnodup hcanonicalBudget ⟨(i,j),hij⟩
          · by_cases hji : j < i
            · rw [value,dif_neg hij,dif_pos hji]
              exact h.box_le A K hdisj hKnodup hcanonicalBudget ⟨(j,i),hji⟩
            · simp only [value,dif_neg hij,dif_neg hji]
              exact hq0
        refine {
          nonneg_q := by simpa only [hq] using hq0
          nonneg_x := fun i j => by rw [hx]; exact hv0 i j
          le_q := fun i j => by rw [hx,hq]; exact hvq i j
          symm := fun i j => by rw [hx,hx]; exact value_swap y A K i j
          diag := fun i => by rw [hx]; simp [value]
          row_sum := fun i => by
            simp_rw [hx]
            rw [hq]
            exact h.degree A K hdisj hKnodup hcanonicalBudget i
          subtour := fun f hf => by
            simp_rw [hx]
            rw [hq]
            exact h.subtour A K hdisj hKnodup hcanonicalBudget f hf }
      · have hinter : (A ∩ K.toFinset).Nonempty := nonempty_iff_ne_empty.mpr hdisj
        obtain ⟨e,he⟩ := hinter
        have heA : e ∈ A := (mem_inter.mp he).1
        have heK : e ∈ K := by simpa using (mem_inter.mp he).2
        have hqzero : eval (orderedMoment y) S N = 0 := by
          rw [hq]
          exact eval_zero_of_pos_neg y heA heK
        have hxzero : (fun i j => eval (orderedMoment y) (insert (i,j) S) N) =
            fun _ _ => 0 := by
          funext i j
          rw [hx]
          exact value_zero_of_pos_neg y heA heK i j
        rw [hqzero,hxzero]
        exact feasible_zero
    · have hqzero : eval (orderedMoment y) S N = 0 := by
        rw [eval_orderedMoment,if_neg hS]
      have hxzero : (fun i j => eval (orderedMoment y) (insert (i,j) S) N) =
          fun _ _ => 0 := by
        funext i j
        rw [eval_orderedMoment,if_neg]
        exact fun hloop => hS fun p hp => hloop p (mem_insert_of_mem hp)
      rw [hqzero,hxzero]
      exact feasible_zero

omit [Fintype V] in
/-- The ordered extension preserves each singleton edge value. -/
theorem projection_orderedMoment (y : Finset (Edge V) → ℝ) (i j : V) :
    orderedMoment y {(i,j)} = projection y i j := by
  have hfree : LoopFree (∅ : Finset (V × V)) := by simp [LoopFree]
  simpa [projection,eval] using eval_insert_orderedMoment y hfree [] i j

/-- The ordered extension preserves each linear TSP objective. -/
theorem objective_orderedMoment (y : Finset (Edge V) → ℝ) (c : V → V → ℝ) :
    objective c (fun i j => orderedMoment y {(i,j)}) = objective c (projection y) := by
  apply congrArg (objective c)
  funext i j
  exact projection_orderedMoment y i j

#print axioms canonical_swap
#print axioms canonicalSet_insert_some
#print axioms eval_orderedMoment
#print axioms eval_insert_orderedMoment
#print axioms to_signed
#print axioms projection_orderedMoment
#print axioms objective_orderedMoment

end

end SALifting
