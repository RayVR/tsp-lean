import PrismAttainment
import SAPrismGauge

/-!
# Correct prism rows from an unshifted cost table

The matrix rows identify each vertical pair without access to the hidden labels.
-/

namespace PrismRows

/-- Find the unique city at cost one, with zero as the unreachable default. -/
def mate {n : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ) (i : Fin n) : Fin n :=
  ((List.finRange n).find? fun j => decide (cost i j = 1)).getD 0

/-- Select one row and attach its cost-one mate. -/
def pairs {n : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).filter fun i => decide (cost i 0 = 0 ∨ cost i 0 = 3)).map
    fun i => (i, mate cost i)

/-- Expand the pairs with alternating orientations. -/
def expand {V : Type*} (orientation : Bool) : List (V × V) → List V
  | [] => []
  | (u, v) :: rest =>
      if orientation then v :: u :: expand (!orientation) rest
      else u :: v :: expand (!orientation) rest

/-- Zero cost identifies the same city. -/
theorem zero_iff_eq {n p : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (i j : Fin n) : cost i j = 0 ↔ j = i := by
  constructor
  · intro hij
    have hz : CombGap.cost (e i) (e j) = 0 := by
      rw [← hcost i j, hij]
      norm_num
    have hb : (e i).2 = (e j).2 := by
      by_cases hb : (e i).2 = (e j).2
      · exact hb
      · by_cases hc : (e i).1 = (e j).1 <;>
          norm_num [CombGap.cost, hb, hc] at hz
    have hc : (e i).1 = (e j).1 := by
      by_cases hc : (e i).1 = (e j).1
      · exact hc
      · norm_num [CombGap.cost, hb, hc] at hz
    apply e.injective
    exact Prod.ext hc.symm hb.symm
  · intro hji
    subst j
    have hz : (cost i i : ℝ) = 0 := by simpa [CombGap.cost] using hcost i i
    exact_mod_cast hz

/-- Cost one identifies the opposite row in the same hidden column. -/
theorem one_iff_column {n p : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (i j : Fin n) :
    cost i j = 1 ↔ (e i).1 = (e j).1 ∧ (e i).2 ≠ (e j).2 := by
  constructor
  · intro hij
    have ho : CombGap.cost (e i) (e j) = 1 := by
      rw [← hcost i j, hij]
      norm_num
    constructor
    · by_cases hc : (e i).1 = (e j).1
      · exact hc
      · by_cases hb : (e i).2 = (e j).2 <;>
          norm_num [CombGap.cost, hb, hc] at ho
    · by_cases hb : (e i).2 = (e j).2
      · by_cases hc : (e i).1 = (e j).1 <;>
          norm_num [CombGap.cost, hb, hc] at ho
      · exact hb
  · rintro ⟨hc, hb⟩
    have ho : (cost i j : ℝ) = 1 := by
      rw [hcost]
      simp [CombGap.cost, hc, hb]
    exact_mod_cast ho

/-- Each city has a city at cost one. -/
private theorem exists_one {n p : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (i : Fin n) : ∃ j, cost i j = 1 := by
  let j := e.symm ((e i).1, !(e i).2)
  refine ⟨j, (one_iff_column cost e hcost i j).2 ?_⟩
  simp [j]

/-- The selected mate has cost one. -/
private theorem mate_is_one {n p : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (i : Fin n) : cost i (mate cost i) = 1 := by
  obtain ⟨j, hj⟩ := exists_one cost e hcost i
  have hisSome : ((List.finRange n).find? fun x => decide (cost i x = 1)).isSome = true :=
    List.find?_isSome.mpr ⟨j, List.mem_finRange j, by simp [hj]⟩
  cases hfind : (List.finRange n).find? (fun x => decide (cost i x = 1)) with
  | none => simp [hfind] at hisSome
  | some x =>
      have hx := List.find?_some hfind
      simp only [decide_eq_true_eq] at hx
      simpa [mate, hfind] using hx

/-- The cost-one entry in a row is the computed mate. -/
theorem mate_spec {n p : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (i j : Fin n) : cost i j = 1 ↔ j = mate cost i := by
  have hmate := mate_is_one cost e hcost i
  constructor
  · intro hij
    have hj := (one_iff_column cost e hcost i j).1 hij
    have hm := (one_iff_column cost e hcost i (mate cost i)).1 hmate
    apply e.injective
    apply Prod.ext
    · exact hj.1.symm.trans hm.1
    · cases hi : (e i).2 <;>
        cases hjb : (e j).2 <;>
          cases hmb : (e (mate cost i)).2 <;> simp_all
  · rintro rfl
    exact hmate

/-- The selected row is the hidden row of city zero. -/
theorem selected_iff_row {n p : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (i : Fin n) :
    cost i 0 = 0 ∨ cost i 0 = 3 ↔ (e i).2 = (e 0).2 := by
  constructor
  · intro hsel
    by_cases hb : (e i).2 = (e 0).2
    · exact hb
    · rcases hsel with hzero | hthree
      · have h := hcost i 0
        rw [hzero] at h
        by_cases hc : (e i).1 = (e 0).1 <;>
          norm_num [CombGap.cost, hb, hc] at h
      · have h := hcost i 0
        rw [hthree] at h
        by_cases hc : (e i).1 = (e 0).1 <;>
          norm_num [CombGap.cost, hb, hc] at h
  · intro hb
    by_cases hc : (e i).1 = (e 0).1
    · left
      have h := hcost i 0
      have : (cost i 0 : ℝ) = 0 := by simpa [CombGap.cost, hb, hc] using h
      exact_mod_cast this
    · right
      have h := hcost i 0
      have : (cost i 0 : ℝ) = 3 := by simpa [CombGap.cost, hb, hc] using h
      exact_mod_cast this

/-- The pair list has one entry for each hidden column. -/
theorem pairs_length {n k : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin (2 * k + 1) × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v)) :
    (pairs cost).length = 2 * k + 1 := by
  let p := 2 * k + 1
  let selected : Finset (Fin n) :=
    Finset.univ.filter fun i => cost i 0 = 0 ∨ cost i 0 = 3
  let column : ↥selected → Fin p := fun i => (e i).1
  have hbij : Function.Bijective column := by
    constructor
    · intro i j hij
      apply Subtype.ext
      apply e.injective
      apply Prod.ext
      · exact hij
      · have hi : cost i 0 = 0 ∨ cost i 0 = 3 := by
          simpa only [selected, Finset.mem_filter, Finset.mem_univ, true_and] using i.property
        have hj : cost j 0 = 0 ∨ cost j 0 = 3 := by
          simpa only [selected, Finset.mem_filter, Finset.mem_univ, true_and] using j.property
        exact ((selected_iff_row cost e hcost i).1 hi).trans
          ((selected_iff_row cost e hcost j).1 hj).symm
    · intro q
      let i := e.symm (q, (e 0).2)
      have hi : cost i 0 = 0 ∨ cost i 0 = 3 :=
        (selected_iff_row cost e hcost i).2 (by simp [i])
      refine ⟨⟨i, by simpa [selected] using hi⟩, ?_⟩
      simp [column, i, p]
  have hselected : selected.card = p := by
    have hcard := Fintype.card_congr (Equiv.ofBijective column hbij)
    simpa [p] using hcard
  let chosen := (List.finRange n).filter fun i =>
    decide (cost i 0 = 0 ∨ cost i 0 = 3)
  have hchosenNodup : chosen.Nodup := (List.nodup_finRange n).filter _
  have hchosenSet : chosen.toFinset = selected := by
    ext i
    simp [chosen, selected]
  calc
    (pairs cost).length = chosen.length := by simp [pairs, chosen]
    _ = chosen.toFinset.card := (List.toFinset_card_of_nodup hchosenNodup).symm
    _ = selected.card := by rw [hchosenSet]
    _ = p := hselected
    _ = 2 * k + 1 := rfl

/-- Flip Boolean labels when the given bit is set. -/
def boolFlip (b : Bool) : Bool ≃ Bool where
  toFun x := x != b
  invFun x := x != b
  left_inv x := by cases x <;> cases b <;> rfl
  right_inv x := by cases x <;> cases b <;> rfl

/-- Normalize the hidden label of city zero to row zero. -/
def normalize {n p : ℕ} [NeZero n] (e : Fin n ≃ Fin p × Bool) : Fin n ≃ Fin p × Bool :=
  e.trans (Equiv.prodCongr (Equiv.refl _) (boolFlip (e 0).2))

/-- Normalization preserves the prism cost. -/
theorem cost_normalize {n p : ℕ} [NeZero n] (e : Fin n ≃ Fin p × Bool)
    (u v : Fin n) :
    CombGap.cost (normalize e u) (normalize e v) = CombGap.cost (e u) (e v) := by
  cases hu : (e u).2 <;> cases hv : (e v).2 <;> cases hzero : (e 0).2 <;>
    simp [CombGap.cost, normalize, boolFlip, hu, hv, hzero]

/-- City zero uses normalized row zero. -/
@[simp] theorem normalize_zero_row {n p : ℕ} [NeZero n] (e : Fin n ≃ Fin p × Bool) :
    (normalize e 0).2 = false := by
  simp [normalize, boolFlip]

/-- A computed mate has the opposite hidden row in the same column. -/
theorem map_mate {n p : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (i : Fin n) : e (mate cost i) = ((e i).1, !(e i).2) := by
  have hm := (one_iff_column cost e hcost i (mate cost i)).1
    (mate_is_one cost e hcost i)
  apply Prod.ext
  · exact hm.1.symm
  · cases hi : (e i).2 <;> cases hm' : (e (mate cost i)).2 <;> simp_all

/-- The expanded selected row corresponds to the standard oriented pair list. -/
private theorem map_expand {n p : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (chosen : List (Fin n))
    (hrow : ∀ i ∈ chosen, (e i).2 = false) (b : Bool) :
    (expand b (chosen.map fun i => (i, mate cost i))).map e =
      PairCycle.orientedVerticesOfPairs
        (PrismAttainment.alternatePairs b (chosen.map fun i => (e i).1)) := by
  induction chosen generalizing b with
  | nil => simp [expand, PrismAttainment.alternatePairs, PairCycle.orientedVerticesOfPairs]
  | cons i rest ih =>
      have hi := hrow i (by simp)
      have hrest : ∀ j ∈ rest, (e j).2 = false := by
        intro j hj
        exact hrow j (by simp [hj])
      have hm := map_mate cost e hcost i
      have hei : e i = ((e i).1, false) := Prod.ext rfl hi
      cases b
      · simp only [List.map_cons, expand, if_false, Bool.not_false,
          PrismAttainment.alternatePairs, PairCycle.orientedVerticesOfPairs_cons]
        simp only [Bool.false_eq_true, if_false, List.map_cons]
        rw [hei, hm, ih hrest true]
        simp [hi]
      · simp only [List.map_cons, expand, if_true, Bool.not_true,
          PrismAttainment.alternatePairs, PairCycle.orientedVerticesOfPairs_cons]
        rw [hei, hm, ih hrest false]
        simp [hi]

/-- A tour and its image through an equivalence have the same tour property. -/
private theorem isTour_of_map {V W : Type*} (e : V ≃ W) {r : V} {l : List V}
    (h : TSPRealTours.IsTour (e r) (l.map e)) : TSPRealTours.IsTour r l := by
  refine ⟨?_, ?_, ?_⟩
  · have hn := h.1.map e.symm.injective
    simpa using hn
  · intro hr
    exact h.2.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
  · intro v
    simpa using h.2.2 (e v)

/-- A tour and its image through an equivalence have the same tour property. -/
private theorem isTour_map {V W : Type*} (e : V ≃ W) {r : V} {l : List V}
    (h : TSPRealTours.IsTour r l) : TSPRealTours.IsTour (e r) (l.map e) := by
  refine ⟨h.1.map e.injective, ?_, ?_⟩
  · intro hr
    obtain ⟨v, hv, hev⟩ := List.mem_map.mp hr
    have hvr : v = r := e.injective hev
    exact h.2.1 (by simpa [hvr] using hv)
  · intro w
    obtain hr | hv := h.2.2 (e.symm w)
    · left
      simpa using congrArg e hr
    · right
      exact List.mem_map.mpr ⟨e.symm w, hv, by simp⟩

/-- A path and its image through the hidden labels have the same cost. -/
private theorem pathCost_map {n p : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (r z : Fin n) (l : List (Fin n)) :
    TSPRealTours.pathCost (fun u v => (cost u v : ℝ)) r l z =
      TSPRealTours.pathCost CombGap.cost (e r) (l.map e) (e z) := by
  induction l generalizing r with
  | nil => simpa [TSPRealTours.pathCost] using hcost r z
  | cons x rest ih =>
      simp only [TSPRealTours.pathCost]
      rw [hcost r x, ih x]
      rfl

/-- The result contains the root and tail of the reconstructed tour. -/
def solve {n : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ) : Option (Fin n × List (Fin n)) :=
  match expand false (pairs cost) with
  | [] => none
  | r :: l => some (r, l)

/-- The row solver gives an optimal prism tour with the correct cost. -/
theorem solve_correct {n k : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (hk : 1 ≤ k) (e₀ : Fin n ≃ Fin (2 * k + 1) × Bool)
    (hcost₀ : ∀ u v, (cost u v : ℝ) = CombGap.cost (e₀ u) (e₀ v)) :
    ∃ r l,
      solve cost = some (r, l) ∧
      expand false (pairs cost) = r :: l ∧
      TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost (fun u v => (cost u v : ℝ)) r l r =
        4 * (2 * k + 1) + 1 ∧
      ∀ r' l', TSPRealTours.IsTour r' l' →
        TSPRealTours.pathCost (fun u v => (cost u v : ℝ)) r l r ≤
          TSPRealTours.pathCost (fun u v => (cost u v : ℝ)) r' l' r' := by
  let p := 2 * k + 1
  let e : Fin n ≃ Fin p × Bool := normalize e₀
  have hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v) := by
    intro u v
    rw [cost_normalize e₀]
    exact hcost₀ u v
  let chosen := (List.finRange n).filter fun i =>
    decide (cost i 0 = 0 ∨ cost i 0 = 3)
  have hpairs : pairs cost = chosen.map fun i => (i, mate cost i) := by
    rfl
  have hchosenLen : chosen.length = p := by
    rw [← show (pairs cost).length = chosen.length by simp [hpairs]]
    exact pairs_length cost e hcost
  have hrow : ∀ i ∈ chosen, (e i).2 = false := by
    intro i hi
    have hsel : cost i 0 = 0 ∨ cost i 0 = 3 := by
      simpa [chosen] using hi
    exact ((selected_iff_row cost e hcost i).1 hsel).trans (normalize_zero_row e₀)
  have hchosenNodup : chosen.Nodup := (List.nodup_finRange n).filter _
  have hcolsNodup : (chosen.map fun i => (e i).1).Nodup := by
    have aux : ∀ xs : List (Fin n), xs.Nodup →
        (∀ i ∈ xs, (e i).2 = false) → (xs.map fun i => (e i).1).Nodup := by
      intro xs hnodup hrows
      induction xs with
      | nil => simp
      | cons i rest ih =>
          simp only [List.map_cons, List.nodup_cons] at hnodup ⊢
          constructor
          · intro hiCol
            obtain ⟨j, hj, hji⟩ := List.mem_map.mp hiCol
            apply hnodup.1
            have hij : i = j := by
              apply e.injective
              apply Prod.ext
              · exact hji.symm
              · exact (hrows i (by simp)).trans (hrows j (by simp [hj])).symm
            simpa [hij] using hj
          · apply ih hnodup.2
            intro j hj
            exact hrows j (by simp [hj])
    exact aux chosen hchosenNodup hrow
  have hcolsAll : ∀ q : Fin p, q ∈ chosen.map fun i => (e i).1 := by
    intro q
    let i := e.symm (q, false)
    have hiSel : cost i 0 = 0 ∨ cost i 0 = 3 :=
      (selected_iff_row cost e hcost i).2 (by
        have hz := normalize_zero_row e₀
        have hiFalse : (e i).2 = false := by simp [i]
        exact hiFalse.trans hz.symm)
    have hi : i ∈ chosen := by simp [chosen, hiSel]
    exact List.mem_map.mpr ⟨i, hi, by simp [i]⟩
  cases hchosen : chosen with
  | nil =>
      simp [hchosen, p] at hchosenLen
  | cons u rest =>
      let cols := rest.map fun i => (e i).1
      have hrestLen : rest.length = 2 * k := by
        simpa [p, hchosen] using hchosenLen
      have hcolsOrder : PairCycle.IsColumnOrder ((e u).1 :: cols) := by
        refine ⟨by simp, ?_, ?_⟩
        · simpa [cols, hchosen] using hcolsNodup
        · intro q
          simpa [cols, hchosen] using hcolsAll q
      have hrestNonempty : cols ≠ [] := by
        intro hnil
        have : cols.length = 0 := by simp [hnil]
        simp [cols, hrestLen] at this
        omega
      have hrestEven : Even cols.length := by
        refine ⟨k, ?_⟩
        simp [cols, hrestLen]
        omega
      let l := mate cost u :: expand true (rest.map fun i => (i, mate cost i))
      have hexpand : expand false (pairs cost) = u :: l := by
        simp [hpairs, hchosen, expand, l]
      have huRow : (e u).2 = false := hrow u (by simp [hchosen])
      have heu : e u = ((e u).1, false) := Prod.ext rfl huRow
      have hmate := map_mate cost e hcost u
      have hmapRest := map_expand cost e hcost rest
        (fun i hi => hrow i (by simp [hchosen, hi])) true
      have hmapL : l.map e =
          ((e u).1, true) :: PairCycle.orientedVerticesOfPairs
            (PrismAttainment.alternatePairs true cols) := by
        simp only [l, List.map_cons]
        rw [hmate, hmapRest]
        simp [huRow, cols]
      have hhiddenTour : TSPRealTours.IsTour (e u) (l.map e) := by
        have ht := PairCycle.isTour_of_pairs (e u).1 false
          (PrismAttainment.alternatePairs true cols) (by
            simpa [PrismAttainment.map_fst_alternatePairs] using hcolsOrder)
        rw [heu, hmapL]
        exact ht
      have htour : TSPRealTours.IsTour u l := isTour_of_map e hhiddenTour
      have hhiddenCost : TSPRealTours.pathCost CombGap.cost (e u) (l.map e) (e u) =
          4 * (2 * k + 1) + 1 := by
        rw [heu, hmapL]
        have hp := PairCycle.pathCost_pairCycle CombGap.cost (e u).1 false
          (PrismAttainment.alternatePairs true cols)
        have hc := PrismAttainment.cycleCost_alternate (e u).1 cols
          hcolsOrder.2.1 hrestNonempty hrestEven
        calc
          TSPRealTours.pathCost CombGap.cost ((e u).1, false)
              (((e u).1, true) :: PairCycle.orientedVerticesOfPairs
                (PrismAttainment.alternatePairs true cols)) ((e u).1, false) =
              PairCycle.cycleCostPairs CombGap.cost (e u).1 false
                (PrismAttainment.alternatePairs true cols) := hp
          _ = (4 : ℝ) * ((cols.length + 1 : ℕ) : ℝ) + 1 := hc
          _ = 4 * (2 * k + 1) + 1 := by simp [cols, hrestLen]
      have htrueCost : TSPRealTours.pathCost (fun u v => (cost u v : ℝ)) u l u =
          4 * (2 * k + 1) + 1 := by
        rw [pathCost_map cost e hcost]
        exact hhiddenCost
      refine ⟨u, l, ?_, hexpand, htour, htrueCost, ?_⟩
      · simp [solve, hexpand]
      · intro r' l' ht'
        haveI : Nontrivial (Fin p) := by
          let z : Fin p := ⟨0, by simp [p]⟩
          let o : Fin p := ⟨1, by simp [p]; omega⟩
          exact ⟨⟨z, o, by intro hzo; have := congrArg Fin.val hzo; simp [z, o] at this⟩⟩
        have hodd : Odd (Fintype.card (Fin p)) := by
          refine ⟨k, ?_⟩
          simp [p]
        have hlower := CombGap.tour_lower hodd (isTour_map e ht')
        rw [htrueCost, pathCost_map cost e hcost]
        simpa [p] using hlower

#print axioms mate_spec
#print axioms zero_iff_eq
#print axioms pairs_length
#print axioms solve_correct

end PrismRows
