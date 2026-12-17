import SelectedCutTours

namespace CheckedWitness
open TSPRealTours SelectedCutTours

/-- Optional residual bounds for a potential-shifted cost table. -/
structure ResidualBounds where
  /-- Upper bound on clean within-false residual costs. -/
  maxFalse : ℚ
  /-- Upper bound on clean within-true residual costs. -/
  maxTrue : ℚ
  /-- Lower bound on clean crossing residual costs. -/
  minCross : ℚ

/-- Untrusted cut proposal on `Fin n` with optional potential and residual bounds. -/
structure CutWitness (n : Nat) where
  /-- Rational cost table. -/
  cost : Fin n → Fin n → ℚ
  /-- Candidate cut indicator. -/
  cut : Fin n → Bool
  /-- Dirty vertex indicator. -/
  dirty : Fin n → Bool
  /-- Optional rational vertex potential. -/
  potential : Option (Fin n → ℚ) := none
  /-- Optional residual bounds for the shifted cost table. -/
  residual : Option ResidualBounds := none

/-- Real cost table lifted from a rational cost table. -/
def realCost {n : Nat} (c : Fin n → Fin n → ℚ) (i j : Fin n) : ℝ :=
  (c i j : ℝ)

/-- Dirty vertices represented as a finite set. -/
def dirtySet {n : Nat} (dirty : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => dirty i = true)

/-- The vertex potential is zero if the witness omits it. -/
def effectivePotential {n : Nat} (w : CutWitness n) : Fin n → ℚ :=
  w.potential.getD (fun _ => 0)

/-- Residual cost after subtraction of the optional vertex potential. -/
def residualCost {n : Nat} (w : CutWitness n) (i j : Fin n) : ℚ :=
  w.cost i j - effectivePotential w i - effectivePotential w j

/-- Exact rational symmetry and clean four-point exchange condition. -/
def ValidCut {n : Nat} (w : CutWitness n) : Prop :=
  (∀ i j : Fin n, w.cost i j = w.cost j i) ∧
  (∀ a b x y : Fin n,
    w.cut a = false → w.cut x = false → w.cut b = true → w.cut y = true →
    w.dirty a = false → w.dirty b = false → w.dirty x = false → w.dirty y = false →
    a ≠ x → b ≠ y →
    w.cost a x + w.cost b y < w.cost a b + w.cost x y)

private theorem not_mem_dirtySet {n : Nat} {dirty : Fin n → Bool} {i : Fin n}
    (h : i ∉ dirtySet dirty) : dirty i = false := by
  simp only [dirtySet, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.not_eq_true] at h
  exact h

/-- A valid rational cut gives a bound of two on clean crossings. -/
theorem clean_crossings_le_two_of_valid {n : Nat} (w : CutWitness n) (hv : ValidCut w)
    (r : Fin n) (l : List (Fin n)) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' →
      pathCost (realCost w.cost) r l r ≤ pathCost (realCost w.cost) r l' r) :
    ((arcs r l r).toFinset.filter
      (fun e => w.cut e.1 ≠ w.cut e.2 ∧
        e.1 ∉ dirtySet w.dirty ∧ e.2 ∉ dirtySet w.dirty)).card ≤ 2 := by
  refine SelectedCutTours.clean_crossings_le_two (realCost w.cost) ?_ w.cut r l ht
    (dirtySet w.dirty) ?_ ho
  · intro i j
    simp [realCost, hv.1 i j]
  · intro a b x y ha hx hb hy da db dx dy hax hby
    have hq := hv.2 a b x y ha hx hb hy
      (not_mem_dirtySet da) (not_mem_dirtySet db)
      (not_mem_dirtySet dx) (not_mem_dirtySet dy) hax hby
    have hr : ((w.cost a x + w.cost b y : ℚ) : ℝ) < ((w.cost a b + w.cost x y : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hq
    simpa [realCost, Rat.cast_add] using hr

/-- A valid rational cut gives the total crossing bound. -/
theorem crossing_bound_of_valid {n : Nat} (w : CutWitness n) (hv : ValidCut w)
    (r : Fin n) (l : List (Fin n)) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' →
      pathCost (realCost w.cost) r l r ≤ pathCost (realCost w.cost) r l' r) :
    crossing w.cut r l r ≤ 2 * (dirtySet w.dirty).card + 2 := by
  refine SelectedCutTours.crossing_bound (realCost w.cost) ?_ w.cut r l ht
    (dirtySet w.dirty) ?_ ho
  · intro i j
    simp [realCost, hv.1 i j]
  · intro a b x y ha hx hb hy da db dx dy hax hby
    have hq := hv.2 a b x y ha hx hb hy
      (not_mem_dirtySet da) (not_mem_dirtySet db)
      (not_mem_dirtySet dx) (not_mem_dirtySet dy) hax hby
    have hr : ((w.cost a x + w.cost b y : ℚ) : ℝ) < ((w.cost a b + w.cost x y : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hq
    simpa [realCost, Rat.cast_add] using hr

/-- Evaluate the predicate for each unordered pair in list order. -/
def allPairs {α : Type*} (p : α → α → Bool) : List α → Bool
  | [] => true
  | a :: xs => xs.all (fun b => p a b) && allPairs p xs

private theorem allPairs_eq_true {α : Type*} {p : α → α → Bool} {xs : List α}
    (h : allPairs p xs = true) :
    ∀ a b, a ∈ xs → b ∈ xs → a ≠ b → p a b = true ∨ p b a = true := by
  induction xs with
  | nil =>
    intro a _ ha
    simp at ha
  | cons x xs ih =>
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true] at h
    intro a b ha hb hne
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · exact Or.inl (h.1 b hb')
    · exact Or.inr (h.1 a ha')
    · exact ih h.2 a b ha' hb' hne

private theorem allPairs_of_forall {α : Type*} {p : α → α → Bool} {xs : List α}
    (hnd : xs.Nodup)
    (hp : ∀ a b, a ∈ xs → b ∈ xs → a ≠ b → p a b = true) :
    allPairs p xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun b hb => hp x b List.mem_cons_self (List.mem_cons_of_mem x hb)
      (fun heq => hx (heq ▸ hb)),
      ih hxs (fun a b ha hb => hp a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))⟩

/-- Clean vertices on the selected side of the cut. -/
def cleanSide {n : Nat} (cut dirty : Fin n → Bool) (side : Bool) : List (Fin n) :=
  (List.finRange n).filter (fun i => cut i == side && !dirty i)

private theorem mem_cleanSide {n : Nat} {cut dirty : Fin n → Bool} {side : Bool} {i : Fin n} :
    i ∈ cleanSide cut dirty side ↔ cut i = side ∧ dirty i = false := by
  simp [cleanSide, List.mem_finRange]

/-- Check symmetry on all unordered pairs of `Fin n`. -/
def checkSymm {n : Nat} (c : Fin n → Fin n → ℚ) : Bool :=
  allPairs (fun i j => decide (c i j = c j i)) (List.finRange n)

private theorem checkSymm_iff {n : Nat} (c : Fin n → Fin n → ℚ) :
    checkSymm c = true ↔ ∀ i j : Fin n, c i j = c j i := by
  constructor
  · intro h i j
    by_cases hij : i = j
    · subst hij
      rfl
    · rcases allPairs_eq_true h i j (List.mem_finRange i) (List.mem_finRange j) hij with h1 | h2
      · exact of_decide_eq_true h1
      · exact (of_decide_eq_true h2).symm
  · intro h
    exact allPairs_of_forall (List.nodup_finRange n)
      (fun i j _ _ _ => decide_eq_true (h i j))

/-- Direct exact checker for symmetry and all clean strict four-point exchanges. -/
def checkDirect {n : Nat} (w : CutWitness n) : Bool :=
  let L := cleanSide w.cut w.dirty false
  let R := cleanSide w.cut w.dirty true
  checkSymm w.cost &&
  allPairs (fun a x =>
    allPairs (fun b y =>
      decide (w.cost a x + w.cost b y < w.cost a b + w.cost x y) &&
      decide (w.cost a x + w.cost b y < w.cost a y + w.cost x b)) R) L

/-- Soundness and completeness of the direct finite checker. -/
theorem checkDirect_iff {n : Nat} (w : CutWitness n) :
    checkDirect w = true ↔ ValidCut w := by
  constructor
  · intro h
    simp only [checkDirect, Bool.and_eq_true] at h
    have hsym : ∀ i j, w.cost i j = w.cost j i := (checkSymm_iff w.cost).mp h.1
    refine ⟨hsym, ?_⟩
    intro a b x y ha hx hb hy da db dx dy hax hby
    have haL : a ∈ cleanSide w.cut w.dirty false := mem_cleanSide.mpr ⟨ha, da⟩
    have hxL : x ∈ cleanSide w.cut w.dirty false := mem_cleanSide.mpr ⟨hx, dx⟩
    have hbR : b ∈ cleanSide w.cut w.dirty true := mem_cleanSide.mpr ⟨hb, db⟩
    have hyR : y ∈ cleanSide w.cut w.dirty true := mem_cleanSide.mpr ⟨hy, dy⟩
    rcases allPairs_eq_true h.2 a x haL hxL hax with haxR | hxaR
    · rcases allPairs_eq_true haxR b y hbR hyR hby with hby1 | hyb1
      · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hby1).1
      · have hlt := of_decide_eq_true ((Bool.and_eq_true _ _).mp hyb1).2
        rw [hsym y b, add_comm (w.cost a b)] at hlt
        simpa [add_comm] using hlt
    · rcases allPairs_eq_true hxaR b y hbR hyR hby with hby2 | hyb2
      · have hlt := of_decide_eq_true ((Bool.and_eq_true _ _).mp hby2).2
        rw [hsym x a, add_comm (w.cost x y)] at hlt
        exact hlt
      · have hlt := of_decide_eq_true ((Bool.and_eq_true _ _).mp hyb2).1
        rw [hsym x a, hsym y b, add_comm (w.cost x y)] at hlt
        exact hlt
  · intro hv
    simp only [checkDirect, Bool.and_eq_true]
    refine ⟨(checkSymm_iff w.cost).mpr hv.1, ?_⟩
    refine allPairs_of_forall ((List.nodup_finRange n).filter _) ?_
    intro a x haL hxL hax
    obtain ⟨ha, da⟩ := mem_cleanSide.mp haL
    obtain ⟨hx, dx⟩ := mem_cleanSide.mp hxL
    refine allPairs_of_forall ((List.nodup_finRange n).filter _) ?_
    intro b y hbR hyR hby
    obtain ⟨hb, db⟩ := mem_cleanSide.mp hbR
    obtain ⟨hy, dy⟩ := mem_cleanSide.mp hyR
    simp only [Bool.and_eq_true]
    exact ⟨decide_eq_true (hv.2 a b x y ha hx hb hy da db dx dy hax hby),
      decide_eq_true (by
        have hlt := hv.2 a y x b ha hx hy hb da dy dx db hax hby.symm
        simpa [hv.1 y b] using hlt)⟩

/-- Each accepted direct test gives the clean edge bound. -/
theorem clean_crossings_le_two_of_checkDirect {n : Nat} (w : CutWitness n)
    (h : checkDirect w = true)
    (r : Fin n) (l : List (Fin n)) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' →
      pathCost (realCost w.cost) r l r ≤ pathCost (realCost w.cost) r l' r) :
    ((arcs r l r).toFinset.filter
      (fun e => w.cut e.1 ≠ w.cut e.2 ∧
        e.1 ∉ dirtySet w.dirty ∧ e.2 ∉ dirtySet w.dirty)).card ≤ 2 :=
  clean_crossings_le_two_of_valid w ((checkDirect_iff w).mp h) r l ht ho

private theorem residual_exchange_iff {n : Nat} (w : CutWitness n) (a b x y : Fin n) :
    residualCost w a x + residualCost w b y < residualCost w a b + residualCost w x y ↔
    w.cost a x + w.cost b y < w.cost a b + w.cost x y := by
  simp only [residualCost]
  constructor <;> intro h <;> linarith

private theorem residualCost_symm {n : Nat} (w : CutWitness n)
    (hsym : ∀ i j, w.cost i j = w.cost j i) (i j : Fin n) :
    residualCost w i j = residualCost w j i := by
  simp only [residualCost, hsym i j]
  ring

/-- Quadratic checker with optional potential and explicit residual bounds. -/
def checkResidual {n : Nat} (w : CutWitness n) : Bool :=
  match w.residual with
  | none => false
  | some bnd =>
    let L := cleanSide w.cut w.dirty false
    let R := cleanSide w.cut w.dirty true
    let r := residualCost w
    checkSymm w.cost &&
    match L, R with
    | [], _ | [_], _ | _, [] | _, [_] => true
    | _, _ =>
      decide (bnd.maxFalse + bnd.maxTrue < 2 * bnd.minCross) &&
      allPairs (fun a x => decide (r a x ≤ bnd.maxFalse)) L &&
      allPairs (fun b y => decide (r b y ≤ bnd.maxTrue)) R &&
      L.all (fun a => R.all (fun b => decide (bnd.minCross ≤ r a b)))

private theorem distinct_of_list_small {α : Type*} {xs : List α} {a x : α}
    (ha : a ∈ xs) (hx : x ∈ xs) (hne : a ≠ x) :
    ∃ u v rest, xs = u :: v :: rest := by
  cases xs with
  | nil => simp at ha
  | cons u tl =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at ha hx
      exact (hne (ha.trans hx.symm)).elim
    | cons v rest =>
      exact ⟨u, v, rest, rfl⟩

/-- The residual test implies the required strict exchanges. -/
theorem checkResidual_sound {n : Nat} (w : CutWitness n) (h : checkResidual w = true) :
    ValidCut w := by
  unfold checkResidual at h
  cases hres : w.residual with
  | none => simp [hres] at h
  | some bnd =>
    simp only [hres, Bool.and_eq_true] at h
    have hsym : ∀ i j, w.cost i j = w.cost j i := (checkSymm_iff w.cost).mp h.1
    have hrsym : ∀ i j, residualCost w i j = residualCost w j i := residualCost_symm w hsym
    refine ⟨hsym, ?_⟩
    intro a b x y ha hx hb hy da db dx dy hax hby
    have haL : a ∈ cleanSide w.cut w.dirty false := mem_cleanSide.mpr ⟨ha, da⟩
    have hxL : x ∈ cleanSide w.cut w.dirty false := mem_cleanSide.mpr ⟨hx, dx⟩
    have hbR : b ∈ cleanSide w.cut w.dirty true := mem_cleanSide.mpr ⟨hb, db⟩
    have hyR : y ∈ cleanSide w.cut w.dirty true := mem_cleanSide.mpr ⟨hy, dy⟩
    obtain ⟨a0, a1, restL, hL⟩ := distinct_of_list_small haL hxL hax
    obtain ⟨b0, b1, restR, hR⟩ := distinct_of_list_small hbR hyR hby
    have hchk := h.2
    rw [hL, hR] at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    have hgap : bnd.maxFalse + bnd.maxTrue < 2 * bnd.minCross :=
      of_decide_eq_true hchk.1.1.1
    have hax_le : residualCost w a x ≤ bnd.maxFalse := by
      rw [hL] at haL hxL
      rcases allPairs_eq_true hchk.1.1.2 a x haL hxL hax with h1 | h2
      · exact of_decide_eq_true h1
      · rw [hrsym a x]
        exact of_decide_eq_true h2
    have hby_le : residualCost w b y ≤ bnd.maxTrue := by
      rw [hR] at hbR hyR
      rcases allPairs_eq_true hchk.1.2 b y hbR hyR hby with h1 | h2
      · exact of_decide_eq_true h1
      · rw [hrsym b y]
        exact of_decide_eq_true h2
    have hab_ge : bnd.minCross ≤ residualCost w a b := by
      rw [hL] at haL
      rw [hR] at hbR
      exact of_decide_eq_true (hchk.2 a haL b hbR)
    have hxy_ge : bnd.minCross ≤ residualCost w x y := by
      rw [hL] at hxL
      rw [hR] at hyR
      exact of_decide_eq_true (hchk.2 x hxL y hyR)
    exact (residual_exchange_iff w a b x y).mp (by linarith)

/-- Each accepted residual test gives the clean edge bound. -/
theorem clean_crossings_le_two_of_checkResidual {n : Nat} (w : CutWitness n)
    (h : checkResidual w = true)
    (r : Fin n) (l : List (Fin n)) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' →
      pathCost (realCost w.cost) r l r ≤ pathCost (realCost w.cost) r l' r) :
    ((arcs r l r).toFinset.filter
      (fun e => w.cut e.1 ≠ w.cut e.2 ∧
        e.1 ∉ dirtySet w.dirty ∧ e.2 ∉ dirtySet w.dirty)).card ≤ 2 :=
  clean_crossings_le_two_of_valid w (checkResidual_sound w h) r l ht ho

/-- Maximum of `f` on pairs in list order. -/
def maxPairsAux {α : Type*} (f : α → α → ℚ) (acc : ℚ) : List α → ℚ
  | [] => acc
  | a :: xs => maxPairsAux f (xs.foldl (fun m b => max m (f a b)) acc) xs

private theorem foldl_max_spec {α : Type*} (g : α → ℚ) (acc : ℚ) (xs : List α) :
    acc ≤ xs.foldl (fun m b => max m (g b)) acc ∧
    ∀ b ∈ xs, g b ≤ xs.foldl (fun m b => max m (g b)) acc := by
  induction xs generalizing acc with
  | nil =>
    exact ⟨le_rfl, fun _ hb => by simp at hb⟩
  | cons x xs ih =>
    obtain ⟨hacc, hmem⟩ := ih (max acc (g x))
    refine ⟨(le_max_left acc (g x)).trans hacc, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact (le_max_right acc (g b)).trans hacc
    · exact hmem b hb'

private theorem maxPairsAux_ge {α : Type*} (f : α → α → ℚ)
    (hsym : ∀ u v, f u v = f v u) (acc : ℚ) (xs : List α) :
    acc ≤ maxPairsAux f acc xs ∧
    ∀ a b, a ∈ xs → b ∈ xs → a ≠ b → f a b ≤ maxPairsAux f acc xs := by
  induction xs generalizing acc with
  | nil =>
    exact ⟨le_rfl, fun _ _ ha => by simp at ha⟩
  | cons x xs ih =>
    let acc' := xs.foldl (fun m b => max m (f x b)) acc
    obtain ⟨hfold_acc, hfold_mem⟩ := foldl_max_spec (f x) acc xs
    obtain ⟨hrec_acc, hrec_mem⟩ := ih acc'
    refine ⟨hfold_acc.trans hrec_acc, ?_⟩
    intro a b ha hb hne
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · exact (hfold_mem b hb').trans hrec_acc
    · rw [hsym a b]
      exact (hfold_mem a ha').trans hrec_acc
    · exact hrec_mem a b ha' hb' hne

/-- A scan for the two smallest values and the index of the first minimum. -/
def twoMinAux {α : Type*} (f : α → ℚ) : α × ℚ × ℚ → List α → α × ℚ × ℚ
  | st, [] => st
  | (best, m1, m2), b :: bs =>
    let v := f b
    let st' :=
      if v < m1 then (b, v, m1)
      else if v < m2 then (best, m1, v)
      else (best, m1, m2)
    twoMinAux f st' bs

/-- The two smallest values and the index of the first minimum. -/
def twoMin {α : Type*} (f : α → ℚ) (b0 b1 : α) (rest : List α) : α × ℚ × ℚ :=
  let v0 := f b0
  let v1 := f b1
  let init := if v0 ≤ v1 then (b0, v0, v1) else (b1, v1, v0)
  twoMinAux f init rest

private theorem twoMinAux_spec {α : Type*} (f : α → ℚ)
    (st : α × ℚ × ℚ) (seen rest : List α)
    (h12 : st.2.1 ≤ st.2.2)
    (hm1 : ∀ b ∈ seen, st.2.1 ≤ f b)
    (hm2 : ∀ b ∈ seen, b ≠ st.1 → st.2.2 ≤ f b) :
    let res := twoMinAux f st rest
    res.2.1 ≤ res.2.2 ∧
    (∀ b ∈ rest ++ seen, res.2.1 ≤ f b) ∧
    (∀ b ∈ rest ++ seen, b ≠ res.1 → res.2.2 ≤ f b) := by
  induction rest generalizing st seen with
  | nil =>
    exact ⟨h12, hm1, hm2⟩
  | cons x xs ih =>
    rcases st with ⟨best, m1, m2⟩
    dsimp only at h12 hm1 hm2
    have hstep :
        let st' :=
          if f x < m1 then (x, f x, m1)
          else if f x < m2 then (best, m1, f x)
          else (best, m1, m2)
        st'.2.1 ≤ st'.2.2 ∧
        (∀ b ∈ x :: seen, st'.2.1 ≤ f b) ∧
        (∀ b ∈ x :: seen, b ≠ st'.1 → st'.2.2 ≤ f b) := by
      split_ifs with hlt1 hlt2
      · refine ⟨le_of_lt hlt1, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact le_rfl
          · exact (le_of_lt hlt1).trans (hm1 b hb')
        · intro b hb hne
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact (hne rfl).elim
          · exact hm1 b hb'
      · refine ⟨not_lt.mp hlt1, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact not_lt.mp hlt1
          · exact hm1 b hb'
        · intro b hb hne
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact le_rfl
          · exact (le_of_lt hlt2).trans (hm2 b hb' hne)
      · refine ⟨h12, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact h12.trans (not_lt.mp hlt2)
          · exact hm1 b hb'
        · intro b hb hne
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact not_lt.mp hlt2
          · exact hm2 b hb' hne
    obtain ⟨h12', hm1', hm2'⟩ := hstep
    obtain ⟨r1, r2, r3⟩ := ih _ (x :: seen) h12' hm1' hm2'
    refine ⟨r1, ?_, ?_⟩
    · intro b hb
      apply r2 b
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      tauto
    · intro b hb hne
      apply r3 b _ hne
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      tauto

private theorem twoMin_spec {α : Type*} (f : α → ℚ) (b0 b1 : α) (rest : List α) :
    let res := twoMin f b0 b1 rest
    (∀ b ∈ b0 :: b1 :: rest, res.2.1 ≤ f b) ∧
    (∀ b ∈ b0 :: b1 :: rest, b ≠ res.1 → res.2.2 ≤ f b) := by
  have hinit :
      let init := if f b0 ≤ f b1 then (b0, f b0, f b1) else (b1, f b1, f b0)
      init.2.1 ≤ init.2.2 ∧
      (∀ b ∈ [b0, b1], init.2.1 ≤ f b) ∧
      (∀ b ∈ [b0, b1], b ≠ init.1 → init.2.2 ≤ f b) := by
    split_ifs with hle
    · refine ⟨hle, ?_, ?_⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact le_rfl
        · exact hle
      · intro b hb hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact (hne rfl).elim
        · exact le_rfl
    · have hlt : f b1 ≤ f b0 := le_of_lt (not_le.mp hle)
      refine ⟨hlt, ?_, ?_⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hlt
        · exact le_rfl
      · intro b hb hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact le_rfl
        · exact (hne rfl).elim
  obtain ⟨h12, hm1, hm2⟩ := hinit
  obtain ⟨_, r1, r2⟩ := twoMinAux_spec f _ [b0, b1] rest h12 hm1 hm2
  refine ⟨?_, ?_⟩
  · intro b hb
    apply r1 b
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    tauto
  · intro b hb hne
    apply r2 b _ hne
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    tauto

/-- The two row minima bound `r a b + r x y` for different `b` and `y`. -/
def pairCrossLower {α : Type*} [DecidableEq α] (ia ix : α × ℚ × ℚ) : ℚ :=
  if ia.1 = ix.1 then min (ia.2.2 + ix.2.1) (ia.2.1 + ix.2.2)
  else ia.2.1 + ix.2.1

private theorem pairCrossLower_comm {α : Type*} [DecidableEq α] (ia ix : α × ℚ × ℚ) :
    pairCrossLower ia ix = pairCrossLower ix ia := by
  unfold pairCrossLower
  by_cases h : ia.1 = ix.1
  · simp [h, min_comm, add_comm]
  · have h' : ix.1 ≠ ia.1 := fun heq => h heq.symm
    simp [h, h', add_comm]

private theorem pairCrossLower_le {α : Type*} [DecidableEq α]
    (r : α → α → ℚ) (a x b y b0 b1 : α) (rest : List α)
    (hb : b ∈ b0 :: b1 :: rest) (hy : y ∈ b0 :: b1 :: rest) (hby : b ≠ y) :
    pairCrossLower (twoMin (r a) b0 b1 rest) (twoMin (r x) b0 b1 rest) ≤ r a b + r x y := by
  obtain ⟨ha1, ha2⟩ := twoMin_spec (r a) b0 b1 rest
  obtain ⟨hx1, hx2⟩ := twoMin_spec (r x) b0 b1 rest
  unfold pairCrossLower
  split_ifs with hsame
  · by_cases hba : b = (twoMin (r a) b0 b1 rest).1
    · have hyx : y ≠ (twoMin (r x) b0 b1 rest).1 := by
        intro hyx
        exact hby (hba.trans (hsame.trans hyx.symm))
      exact (min_le_right _ _).trans (add_le_add (ha1 b hb) (hx2 y hy hyx))
    · exact (min_le_left _ _).trans (add_le_add (ha2 b hb hba) (hx1 y hy))
  · exact add_le_add (ha1 b hb) (hx1 y hy)

/-- The quadratic test uses two minima in each row of `L` and a pair maximum on `R`. -/
def checkTwoMinSide {n : Nat} (r : Fin n → Fin n → ℚ) (L R : List (Fin n)) : Bool :=
  match L, R with
  | [], _ => true
  | [_], _ => true
  | _, [] => true
  | _, [_] => true
  | _, b0 :: b1 :: rest =>
    let maxR := maxPairsAux r (r b0 b1) (b0 :: b1 :: rest)
    let rows := L.map (fun a => (a, twoMin (r a) b0 b1 rest))
    allPairs (fun p q => decide (r p.1 q.1 + maxR < pairCrossLower p.2 q.2)) rows

private theorem checkTwoMinSide_sound {n : Nat} (r : Fin n → Fin n → ℚ)
    (hsym : ∀ i j, r i j = r j i) (L R : List (Fin n))
    (h : checkTwoMinSide r L R = true) :
    ∀ a x b y, a ∈ L → x ∈ L → b ∈ R → y ∈ R → a ≠ x → b ≠ y →
      r a x + r b y < r a b + r x y := by
  intro a x b y haL hxL hbR hyR hax hby
  obtain ⟨a0, a1, restL, hL⟩ := distinct_of_list_small haL hxL hax
  obtain ⟨b0, b1, restR, hR⟩ := distinct_of_list_small hbR hyR hby
  subst hL
  subst hR
  unfold checkTwoMinSide at h
  dsimp only at h
  let f : Fin n → Fin n × Fin n × ℚ × ℚ := fun u => (u, twoMin (r u) b0 b1 restR)
  have hfa : f a ∈ (a0 :: a1 :: restL).map f := List.mem_map_of_mem haL
  have hfx : f x ∈ (a0 :: a1 :: restL).map f := List.mem_map_of_mem hxL
  have hne : f a ≠ f x := fun heq => hax (congrArg Prod.fst heq)
  have hpair : r a x + maxPairsAux r (r b0 b1) (b0 :: b1 :: restR) <
      pairCrossLower (twoMin (r a) b0 b1 restR) (twoMin (r x) b0 b1 restR) := by
    rcases allPairs_eq_true h (f a) (f x) hfa hfx hne with h1 | h2
    · exact of_decide_eq_true h1
    · have hlt := of_decide_eq_true h2
      rw [hsym x a, pairCrossLower_comm] at hlt
      exact hlt
  have hmax : r b y ≤ maxPairsAux r (r b0 b1) (b0 :: b1 :: restR) :=
    (maxPairsAux_ge r hsym (r b0 b1) (b0 :: b1 :: restR)).2 b y hbR hyR hby
  have hlow : pairCrossLower (twoMin (r a) b0 b1 restR) (twoMin (r x) b0 b1 restR) ≤
      r a b + r x y :=
    pairCrossLower_le r a x b y b0 b1 restR hbR hyR hby
  linarith

/-- The two row minima use the specified potential on each side. -/
def checkTwoMin {n : Nat} (w : CutWitness n) : Bool :=
  let L := cleanSide w.cut w.dirty false
  let R := cleanSide w.cut w.dirty true
  let r := residualCost w
  checkSymm w.cost && (checkTwoMinSide r L R || checkTwoMinSide r R L)

/-- Soundness of the quadratic two-min checker. -/
theorem checkTwoMin_sound {n : Nat} (w : CutWitness n) (h : checkTwoMin w = true) :
    ValidCut w := by
  simp only [checkTwoMin, Bool.and_eq_true, Bool.or_eq_true] at h
  have hsym : ∀ i j, w.cost i j = w.cost j i := (checkSymm_iff w.cost).mp h.1
  have hrsym : ∀ i j, residualCost w i j = residualCost w j i := residualCost_symm w hsym
  refine ⟨hsym, ?_⟩
  intro a b x y ha hx hb hy da db dx dy hax hby
  have haL : a ∈ cleanSide w.cut w.dirty false := mem_cleanSide.mpr ⟨ha, da⟩
  have hxL : x ∈ cleanSide w.cut w.dirty false := mem_cleanSide.mpr ⟨hx, dx⟩
  have hbR : b ∈ cleanSide w.cut w.dirty true := mem_cleanSide.mpr ⟨hb, db⟩
  have hyR : y ∈ cleanSide w.cut w.dirty true := mem_cleanSide.mpr ⟨hy, dy⟩
  apply (residual_exchange_iff w a b x y).mp
  rcases h.2 with hLR | hRL
  · exact checkTwoMinSide_sound (residualCost w) hrsym _ _ hLR a x b y haL hxL hbR hyR hax hby
  · have hlt := checkTwoMinSide_sound (residualCost w) hrsym _ _ hRL b y a x hbR hyR haL hxL hby hax
    rw [hrsym b a, hrsym y x, add_comm (residualCost w b y)] at hlt
    exact hlt

/-- Each accepted test with two row minima gives the clean edge bound. -/
theorem clean_crossings_le_two_of_checkTwoMin {n : Nat} (w : CutWitness n)
    (h : checkTwoMin w = true)
    (r : Fin n) (l : List (Fin n)) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' →
      pathCost (realCost w.cost) r l r ≤ pathCost (realCost w.cost) r l' r) :
    ((arcs r l r).toFinset.filter
      (fun e => w.cut e.1 ≠ w.cut e.2 ∧
        e.1 ∉ dirtySet w.dirty ∧ e.2 ∉ dirtySet w.dirty)).card ≤ 2 :=
  clean_crossings_le_two_of_valid w (checkTwoMin_sound w h) r l ht ho

#print axioms clean_crossings_le_two_of_valid
#print axioms crossing_bound_of_valid
#print axioms checkDirect_iff
#print axioms clean_crossings_le_two_of_checkDirect
#print axioms checkResidual_sound
#print axioms clean_crossings_le_two_of_checkResidual
#print axioms checkTwoMin_sound
#print axioms clean_crossings_le_two_of_checkTwoMin

section Examples

/-- Four clean vertices with fractional costs. -/
def exClean : CutWitness 4 where
  cost i j :=
    if i = j then 0
    else if (i.val < 2) = (j.val < 2) then (3 : ℚ) / 2
    else (5 : ℚ) / 2
  cut i := decide (2 ≤ i.val)
  dirty _ := false
  residual := some ⟨3 / 2, 3 / 2, 5 / 2⟩

theorem exClean_direct : checkDirect exClean = true := by decide +kernel
theorem exClean_twoMin : checkTwoMin exClean = true := by decide +kernel
theorem exClean_residual : checkResidual exClean = true := by decide +kernel

/-- The clean example has a certified cut. -/
theorem exClean_tour_bound (r : Fin 4) (l : List (Fin 4)) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' →
      pathCost (realCost exClean.cost) r l r ≤ pathCost (realCost exClean.cost) r l' r) :
    ((arcs r l r).toFinset.filter
      (fun e => exClean.cut e.1 ≠ exClean.cut e.2 ∧
        e.1 ∉ dirtySet exClean.dirty ∧ e.2 ∉ dirtySet exClean.dirty)).card ≤ 2 :=
  clean_crossings_le_two_of_checkDirect exClean exClean_direct r l ht ho

/-- Vertex `4` is an exception for this cut. -/
def exDirtyCost (i j : Fin 5) : ℚ :=
  if i = j then 0
  else if (i.val = 4 ∧ j.val < 2) ∨ (j.val = 4 ∧ i.val < 2) then 4
  else if i.val = 4 ∨ j.val = 4 then 0
  else if (i.val < 2) = (j.val < 2) then 1
  else 3

def exDirty : CutWitness 5 where
  cost := exDirtyCost
  cut i := decide (2 ≤ i.val ∧ i.val < 4)
  dirty i := decide (i.val = 4)

def exDirtyMissing : CutWitness 5 where
  cost := exDirtyCost
  cut i := decide (2 ≤ i.val ∧ i.val < 4)
  dirty _ := false

theorem exDirty_direct : checkDirect exDirty = true := by decide +kernel
theorem exDirty_twoMin : checkTwoMin exDirty = true := by decide +kernel
theorem exDirtyMissing_direct_false : checkDirect exDirtyMissing = false := by decide +kernel
theorem exDirtyMissing_twoMin_false : checkTwoMin exDirtyMissing = false := by decide +kernel

/-- The two row minima suffice with one cheap column. -/
def exCheapColumn : CutWitness 6 where
  cost i j :=
    if i = j then 0
    else if (i.val < 3) = (j.val < 3) then 1
    else if (i.val < 3 ∧ j.val = 3) ∨ (j.val < 3 ∧ i.val = 3) then 0
    else 3
  cut i := decide (3 ≤ i.val)
  dirty _ := false
  residual := some ⟨1, 1, 0⟩

theorem exCheapColumn_twoMin : checkTwoMin exCheapColumn = true := by decide +kernel
theorem exCheapColumn_residual_false : checkResidual exCheapColumn = false := by decide +kernel
theorem exCheapColumn_direct : checkDirect exCheapColumn = true := by decide +kernel

/-- A potential makes the residual test succeed. -/
def exPotentialCost (i j : Fin 6) : ℚ :=
  if i = j then 0
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 10
  else if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then 10
  else if (i.val < 3) = (j.val < 3) then 0
  else if (i.val < 2 ∧ 3 ≤ j.val ∧ j.val < 5) ∨ (j.val < 2 ∧ 3 ≤ i.val ∧ i.val < 5) then 11
  else 1

def exPotentialUnshifted : CutWitness 6 where
  cost := exPotentialCost
  cut i := decide (3 ≤ i.val)
  dirty _ := false

def exPotentialShifted : CutWitness 6 where
  cost := exPotentialCost
  cut i := decide (3 ≤ i.val)
  dirty _ := false
  potential := some (fun i => if i.val = 2 ∨ i.val = 5 then -5 else 5)
  residual := some ⟨0, 0, 1⟩

theorem exPotentialUnshifted_direct : checkDirect exPotentialUnshifted = true := by decide +kernel
theorem exPotentialUnshifted_twoMin_false :
    checkTwoMin exPotentialUnshifted = false := by decide +kernel
theorem exPotentialShifted_twoMin : checkTwoMin exPotentialShifted = true := by decide +kernel
theorem exPotentialShifted_residual : checkResidual exPotentialShifted = true := by decide +kernel

/-- The potential gives a certified cut. -/
theorem exPotentialShifted_tour_bound (r : Fin 6) (l : List (Fin 6)) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' →
      pathCost (realCost exPotentialShifted.cost) r l r ≤
        pathCost (realCost exPotentialShifted.cost) r l' r) :
    ((arcs r l r).toFinset.filter
      (fun e => exPotentialShifted.cut e.1 ≠ exPotentialShifted.cut e.2 ∧
        e.1 ∉ dirtySet exPotentialShifted.dirty ∧
        e.2 ∉ dirtySet exPotentialShifted.dirty)).card ≤ 2 :=
  clean_crossings_le_two_of_checkTwoMin exPotentialShifted exPotentialShifted_twoMin r l ht ho

/-- The test rejects asymmetry at a dirty vertex. -/
def exAsymDirty : CutWitness 5 where
  cost i j :=
    if i.val = 0 ∧ j.val = 4 then 1
    else if i.val = 4 ∧ j.val = 0 then 2
    else exDirtyCost i j
  cut i := decide (2 ≤ i.val ∧ i.val < 4)
  dirty i := decide (i.val = 4)
  residual := some ⟨1, 1, 3⟩

theorem exAsymDirty_direct_false : checkDirect exAsymDirty = false := by decide +kernel
theorem exAsymDirty_twoMin_false : checkTwoMin exAsymDirty = false := by decide +kernel
theorem exAsymDirty_residual_false : checkResidual exAsymDirty = false := by decide +kernel

/-- The test rejects an exact tie. -/
def exTie : CutWitness 4 where
  cost i j :=
    if i = j then 0
    else if (i.val < 2) = (j.val < 2) then 1
    else 1
  cut i := decide (2 ≤ i.val)
  dirty _ := false
  residual := some ⟨1, 1, 1⟩

theorem exTie_direct_false : checkDirect exTie = false := by decide +kernel
theorem exTie_twoMin_false : checkTwoMin exTie = false := by decide +kernel
theorem exTie_residual_false : checkResidual exTie = false := by decide +kernel

#print axioms exClean_tour_bound
#print axioms exPotentialShifted_tour_bound

end Examples

end CheckedWitness
