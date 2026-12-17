import PrismScan
import PrismRows

/-!
# Fixed prism scan

The screen code does not use costs. It contains the city tour that the row solver makes.
-/

namespace MatrixTour

/-- Code for one ordered city pair and a specified city list. -/
def pairCodeOn {n : ℕ} (rows : List (Fin n)) (u v : Fin n) : List Bool :=
  rows.flatMap fun j => [decide (j = u), decide (j = v)]

/-- Code for one ordered city pair and all cities. -/
def pairCode {n : ℕ} (u v : Fin n) : List Bool :=
  pairCodeOn (List.finRange n) u v

/-- Code for each adjacent city pair in a list. -/
def tourCode {n : ℕ} : List (Fin n) → List Bool
  | u :: v :: rest => pairCode u v ++ tourCode rest
  | _ => []

/-- Equal pair codes have equal bits at each city in the list. -/
private theorem pairCodeOn_eq {n : ℕ} {rows : List (Fin n)} {u v u' v' : Fin n}
    (h : pairCodeOn rows u v = pairCodeOn rows u' v') {j : Fin n} (hj : j ∈ rows) :
    decide (j = u) = decide (j = u') ∧ decide (j = v) = decide (j = v') := by
  induction rows with
  | nil => simp at hj
  | cons x rows ih =>
      simp only [pairCodeOn, List.flatMap_cons, List.cons_append, List.nil_append] at h
      have hfirst : decide (x = u) = decide (x = u') := by
        exact List.cons.inj h |>.1
      have htail := List.cons.inj h |>.2
      have hsecond : decide (x = v) = decide (x = v') := by
        exact List.cons.inj htail |>.1
      have hrest : pairCodeOn rows u v = pairCodeOn rows u' v' :=
        List.cons.inj htail |>.2
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact ⟨hfirst, hsecond⟩
      · exact ih hrest hj

/-- The fixed code identifies its ordered city pair. -/
theorem pairCode_injective {n : ℕ} : Function.Injective
    (fun p : Fin n × Fin n => pairCode p.1 p.2) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have hu := (pairCodeOn_eq h (List.mem_finRange u)).1
  have hv := (pairCodeOn_eq h (List.mem_finRange v)).2
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hu hv
  have huu : u = u' := by
    by_cases h' : u = u'
    · exact h'
    · simp [h'] at hu
  have hvv : v = v' := by
    by_cases h' : v = v'
    · exact h'
    · simp [h'] at hv
  simp [huu, hvv]

/-- Each pair code has two bits for each city. -/
@[simp] theorem pairCode_length {n : ℕ} (u v : Fin n) :
    (pairCode u v).length = 2 * n := by
  simp [pairCode, pairCodeOn, List.length_flatMap]
  omega

/-- If two divides the city list length, the code length is the city count times that length. -/
theorem tourCode_length {n : ℕ} {tour : List (Fin n)} (heven : Even tour.length) :
    (tourCode tour).length = n * tour.length :=
  match tour with
  | [] => by simp [tourCode]
  | [_] => by simp at heven
  | u :: v :: rest => by
      have hrest : Even rest.length := by
        rcases heven with ⟨q, hq⟩
        refine ⟨q - 1, ?_⟩
        simp at hq
        omega
      rw [show tourCode (u :: v :: rest) = pairCode u v ++ tourCode rest by rfl,
        List.length_append, pairCode_length, tourCode_length hrest]
      simp [Nat.mul_add, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      omega

/-- The tour code is injective when two divides each list length. -/
theorem tourCode_injective_even {n : ℕ} [NeZero n]
    {xs ys : List (Fin n)} (hxs : Even xs.length) (hys : Even ys.length)
    (hcode : tourCode xs = tourCode ys) : xs = ys := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hlen : xs.length = ys.length := by
    have hc := congrArg List.length hcode
    rw [tourCode_length hxs, tourCode_length hys] at hc
    exact Nat.mul_left_cancel hn hc
  cases xs with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons u xs =>
      cases xs with
      | nil => simp at hxs
      | cons v rest =>
          cases ys with
          | nil => simp at hlen
          | cons u' ys =>
              cases ys with
              | nil => simp at hlen
              | cons v' rest' =>
                  simp only [tourCode] at hcode
                  have hpLen : (pairCode u v).length = (pairCode u' v').length := by simp
                  have hp := List.append_inj_left hcode hpLen
                  have hpairs : (u, v) = (u', v') :=
                    (pairCode_injective : Function.Injective
                      (fun p : Fin n × Fin n => pairCode p.1 p.2)) hp
                  have htail : tourCode rest = tourCode rest' := by
                    rw [hp] at hcode
                    simpa using hcode
                  have hrestEven : Even rest.length := by
                    rcases hxs with ⟨q, hq⟩
                    refine ⟨q - 1, ?_⟩
                    simp at hq
                    omega
                  have hrestEven' : Even rest'.length := by
                    rcases hys with ⟨q, hq⟩
                    refine ⟨q - 1, ?_⟩
                    simp at hq
                    omega
                  have hrests := tourCode_injective_even hrestEven hrestEven' htail
                  rcases hpairs with ⟨rfl, rfl⟩
                  simp [hrests]
termination_by xs.length

/-- A selected matrix row is the fixed code of its ordered pair. -/
theorem marks_eq_pairCode {n p : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (i : Fin n) (t : Bool) (hkeep : cost i 0 = 0 ∨ cost i 0 = 3) :
    PrismScan.marks t (PrismScan.keep (cost i 0))
        ((List.finRange n).map (cost i)) =
      if t then pairCode (PrismRows.mate cost i) i
      else pairCode i (PrismRows.mate cost i) := by
  have hk : PrismScan.keep (cost i 0) = true := by simp [PrismScan.keep, hkeep]
  rw [hk]
  cases t
  · simp only [PrismScan.marks, if_true, pairCode, pairCodeOn, List.flatMap_map,
      Function.comp_apply, Bool.false_eq_true, if_false]
    apply congrArg (fun f => List.flatMap f (List.finRange n))
    funext j
    simp [PrismScan.pixel, PrismRows.zero_iff_eq cost e hcost,
      PrismRows.mate_spec cost e hcost]
  · simp only [PrismScan.marks, if_true, pairCode, pairCodeOn, List.flatMap_map,
      Function.comp_apply, if_pos rfl]
    apply congrArg (fun f => List.flatMap f (List.finRange n))
    funext j
    simp [PrismScan.pixel, PrismRows.zero_iff_eq cost e hcost,
      PrismRows.mate_spec cost e hcost]

/-- The screen of a row list gives the code of its expanded selected pairs. -/
theorem screen_eq_tourCode_rows {n p : ℕ} [NeZero n]
    (cost : Fin n → Fin n → ℕ) (e : Fin n ≃ Fin p × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v))
    (rows : List (Fin n)) (t : Bool) :
    PrismScan.screen cost t rows =
      tourCode (PrismRows.expand t
        ((rows.filter fun i => decide (cost i 0 = 0 ∨ cost i 0 = 3)).map
          fun i => (i, PrismRows.mate cost i))) := by
  induction rows generalizing t with
  | nil => simp [PrismScan.screen, PrismRows.expand, tourCode]
  | cons i rows ih =>
      by_cases hkeep : cost i 0 = 0 ∨ cost i 0 = 3
      · have hk : PrismScan.keep (cost i 0) = true := by simp [PrismScan.keep, hkeep]
        cases t
        · have hm := marks_eq_pairCode cost e hcost i false hkeep
          rw [hk] at hm
          simp [PrismScan.screen, hk, hkeep, hm, ih, PrismRows.expand, tourCode]
        · have hm := marks_eq_pairCode cost e hcost i true hkeep
          rw [hk] at hm
          simp [PrismScan.screen, hk, hkeep, hm, ih, PrismRows.expand, tourCode]
      · have hk : PrismScan.keep (cost i 0) = false := by simp [PrismScan.keep, hkeep]
        cases t <;>
          simp [PrismScan.screen, hk, hkeep, PrismScan.marks, ih, PrismRows.expand, tourCode]

/-- The screen code contains the city tour that the row solver makes. -/
theorem screen_eq_tourCode {n k : ℕ} [NeZero n]
    (cost : Fin n → Fin n → ℕ) (e : Fin n ≃ Fin (2 * k + 1) × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v)) :
    PrismScan.screen cost false (List.finRange n) =
      tourCode (PrismRows.expand false (PrismRows.pairs cost)) := by
  simpa [PrismRows.pairs] using
    screen_eq_tourCode_rows cost e hcost (List.finRange n) false

/-- Get an allowed matrix charge from its two bits. -/
def decodeCharge : List Bool → Option ℕ
  | [true, true] => some 0
  | [false, true] => some 1
  | [true, false] => some 3
  | [false, false] => some 4
  | _ => none

/-- Each allowed matrix charge has one unique bit pattern. -/
theorem decodeCharge_bits (x : ℕ) (hx : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4) :
    decodeCharge (PrismScan.bits x) = some x := by
  rcases hx with rfl | rfl | rfl | rfl <;>
    decide

/-- The expanded city list has two cities for each pair. -/
theorem expand_length {n : ℕ} (b : Bool) (ps : List (Fin n × Fin n)) :
    (PrismRows.expand b ps).length = 2 * ps.length := by
  induction ps generalizing b with
  | nil => simp [PrismRows.expand]
  | cons p ps ih =>
      rcases p with ⟨u, v⟩
      cases b <;> simp [PrismRows.expand, ih, Nat.mul_add]

/-- Two divides the expanded city list length. -/
theorem expand_even {n : ℕ} (b : Bool) (ps : List (Fin n × Fin n)) :
    Even (PrismRows.expand b ps).length := by
  rw [expand_length]
  exact even_two_mul ps.length

/-- The machine output has one bit for each matrix entry. -/
theorem screen_length {n k : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (e : Fin n ≃ Fin (2 * k + 1) × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v)) :
    (PrismScan.screen cost false (List.finRange n)).length = n ^ 2 := by
  rw [screen_eq_tourCode cost e hcost]
  rw [tourCode_length (expand_even false (PrismRows.pairs cost))]
  rw [expand_length, PrismRows.pairs_length cost e hcost]
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hcard
  nlinarith [hcard]

/-- The machine reads the matrix and gives the code for a minimum tour. -/
theorem machine_correct {n k : ℕ} [NeZero n] (cost : Fin n → Fin n → ℕ)
    (hk : 1 ≤ k) (e : Fin n ≃ Fin (2 * k + 1) × Bool)
    (hcost : ∀ u v, (cost u v : ℝ) = CombGap.cost (e u) (e v)) :
    let output := tourCode (PrismRows.expand false (PrismRows.pairs cost))
    PrismScan.tick^[2 * n ^ 2 + n + 2]
        (some (Turing.TM2.init 0 (PrismScan.input cost (List.finRange n)))) =
          some (PrismScan.terminal output) ∧
      PrismScan.tick (some (PrismScan.terminal output)) = none ∧
      (PrismScan.input cost (List.finRange n)).length = 3 * n ^ 2 ∧
      ∃ r l,
        PrismRows.solve cost = some (r, l) ∧
        PrismRows.expand false (PrismRows.pairs cost) = r :: l ∧
        TSPRealTours.IsTour r l ∧
        TSPRealTours.pathCost (fun u v => (cost u v : ℝ)) r l r =
          4 * (2 * k + 1) + 1 ∧
        ∀ r' l', TSPRealTours.IsTour r' l' →
          TSPRealTours.pathCost (fun u v => (cost u v : ℝ)) r l r ≤
            TSPRealTours.pathCost (fun u v => (cost u v : ℝ)) r' l' r' := by
  dsimp only
  have hscreen := screen_eq_tourCode cost e hcost
  have hlength := screen_length cost e hcost
  have hrun := PrismScan.run cost
  dsimp only at hrun
  rw [hscreen] at hrun hlength
  rw [hlength] at hrun
  have hsteps : n * (n + 1) + n ^ 2 + 2 = 2 * n ^ 2 + n + 2 := by ring
  rw [hsteps] at hrun
  refine ⟨hrun.1, hrun.2, PrismScan.input_length cost, ?_⟩
  exact PrismRows.solve_correct cost hk e hcost

private def relabelSix (i : Fin 6) : Fin 3 × Bool :=
  match i.val with
  | 0 => (1, true)
  | 1 => (2, false)
  | 2 => (0, true)
  | 3 => (1, false)
  | 4 => (0, false)
  | _ => (2, true)

private def relabeledCostSix (u v : Fin 6) : ℕ :=
  (if (relabelSix u).2 = (relabelSix v).2 then 0 else 1) +
    3 * if (relabelSix u).1 = (relabelSix v).1 then 0 else 1

#guard PrismScan.screen relabeledCostSix false (List.finRange 6) =
  tourCode (PrismRows.expand false (PrismRows.pairs relabeledCostSix))

#guard decodeCharge (PrismScan.bits 3) = some 3

#print axioms pairCode_injective
#print axioms tourCode_injective_even
#print axioms screen_eq_tourCode
#print axioms decodeCharge_bits
#print axioms machine_correct
