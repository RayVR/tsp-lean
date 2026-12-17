import PrismMachine
import PrismRank
import SAEquivalence

/-!
The input has a unary column count, a zero delimiter and two bits for each matrix entry.
The labels specify the columns. The machine reads the matrix without a membership test.
-/

namespace PrismAlgorithm
open PrismMachine PairCycle PrismAttainment TSPRealTours StandardSA Turing

abbrev City (p : ℕ) := Fin p × Bool

def cities (p : ℕ) : List (City p) := List.finRange p ×ˢ [false,true]

def entry {p : ℕ} (u v : City p) : List Bool :=
  [decide (u.2 ≠ v.2), decide (u.1 ≠ v.1)]

def table (p : ℕ) : List Bool :=
  (cities p ×ˢ cities p).flatMap fun e => entry e.1 e.2

def input (p : ℕ) := unary p ++ false :: table p

/-- Each entry gives the row and column charges of the same cost matrix. -/
theorem entry_spec {p : ℕ} (u v : City p) :
    ∃ b d : Bool, entry u v = [b,d] ∧
      CombGap.cost u v = (if b then 1 else 0) + 3 * (if d then 1 else 0) := by
  refine ⟨_,_,rfl,?_⟩
  simp [CombGap.cost]

theorem cities_spec (p : ℕ) :
    (cities p).Nodup ∧ (∀ u, u ∈ cities p) ∧ (cities p).length = 2*p := by
  refine ⟨(List.nodup_finRange p).product (by decide : [false,true].Nodup),?_,?_⟩
  · rintro ⟨u,b⟩
    cases b <;> simp [cities,List.mem_product]
  · simp [cities,List.length_product,mul_comm]

theorem table_length (p : ℕ) : (table p).length = 8*p^2 := by
  simp only [table,List.length_flatMap,entry,List.length_cons,List.length_nil,List.map_const',
    List.sum_replicate,smul_eq_mul,List.length_product,(cities_spec p).2.2]
  ring

def encode {p : ℕ} (l : List (City p)) : List Bool :=
  l.flatMap fun v => word v.1.val v.2

private def pairWords : Bool → List ℕ → List Bool
  | _, [] => []
  | b, i :: l => word i b ++ word i (!b) ++ pairWords (!b) l

private theorem encode_eq {p : ℕ} (b : Bool) (cols : List (Fin p)) :
    encode (orientedVerticesOfPairs (alternatePairs b cols)) =
      pairWords b (cols.map Fin.val) := by
  induction cols generalizing b with
  | nil => rfl
  | cons i rest ih =>
    simp only [alternatePairs,orientedVerticesOfPairs_cons,List.map_cons,pairWords]
    rw [← ih]
    simp [encode]

private theorem pairWords_range (n i : ℕ) :
    answer i ++ pairWords (parity i) (List.range' i n) = answer (i+n) := by
  induction n generalizing i with
  | zero => simp [pairWords]
  | succ n ih =>
    rw [List.range'_succ,pairWords, show i+(n+1) = i+1+n by omega, ← ih (i+1)]
    simp [answer,parity]

def rest (n : ℕ) := (List.finRange n).map Fin.succ

def tour (n : ℕ) : List (City (n+1)) :=
  (0,true) :: orientedVerticesOfPairs (alternatePairs true (rest n))

theorem encode_tour (n : ℕ) :
    encode ((0,false) :: tour n) = answer (n+1) := by
  have h : (0,false) :: tour n =
      orientedVerticesOfPairs (alternatePairs false (List.finRange (n+1))) := by
    rw [List.finRange_succ]
    rfl
  rw [h,encode_eq,List.map_coe_finRange,List.range_eq_range']
  simpa [answer,parity] using pairWords_range (n+1) 0

/-- The fixed machine halts with the encoded tour on the output stack. -/
theorem print_tour (n : ℕ) :
    tick^[9*(n+1)^2+3*(n+1)+3] (some (TM2.init 0 (input (n+1)))) =
      some (terminal (encode ((0,false) :: tour n))) ∧
    tick (some (terminal (encode ((0,false) :: tour n)))) = none := by
  refine ⟨?_,rfl⟩
  rw [encode_tour]
  have h := PrismMachine.run (n+1) (table (n+1))
  rw [table_length,show (n+1)^2+3*(n+1)+8*(n+1)^2+3 = 9*(n+1)^2+3*(n+1)+3 by ring] at h
  exact h

/-- The alternating list gives a minimum tour for an odd number of columns. -/
theorem tour_spec (k : ℕ) (hk : 1 ≤ k) :
    let p := 2*k+1
    let r : City p := (0,false)
    IsTour r (tour (2*k)) ∧
    pathCost CombGap.cost r (tour (2*k)) r = 4 * (p : ℝ) + 1 ∧
    ∀ (a : City p) l, IsTour a l →
      pathCost CombGap.cost r (tour (2*k)) r ≤ pathCost CombGap.cost a l a := by
  intro p r
  have ho : Odd (Fintype.card (Fin p)) := ⟨k,Fintype.card_fin _⟩
  have hn : 3 ≤ Fintype.card (Fin p) := by rw [Fintype.card_fin]; dsimp [p]; omega
  letI : Nontrivial (Fin p) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hord : IsColumnOrder (0 :: rest (2*k)) := by
    unfold rest
    rw [← List.finRange_succ]
    exact ⟨by simp, List.nodup_finRange _, fun _ => List.mem_finRange _⟩
  have he : pathCost CombGap.cost r (tour (2*k)) r = 4 * (p : ℝ) + 1 := by
    have hp := pathCost_pairCycle CombGap.cost (0 : Fin p) false
      (alternatePairs true (rest (2*k)))
    have hlen : (rest (2*k)).length = 2*k := by simp [rest]
    have hne : rest (2*k) ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    have heven : Even (rest (2*k)).length := ⟨k, by omega⟩
    rw [cycleCost_alternate _ _ hord.2.1 hne heven, hlen] at hp
    exact hp
  refine ⟨?_,he,fun a l h => he.trans_le ?_⟩
  · apply isTour_of_pairs (0 : Fin p) false (alternatePairs true (rest (2*k)))
    simpa using hord
  · simpa only [Fintype.card_fin] using CombGap.tour_lower ho h

local instance cityOrder (p : ℕ) : LinearOrder (Fin p × Bool) :=
  let ord := LinearOrder.lift' (toLex : Fin p × Bool → Fin p ×ₗ Bool) toLex.injective
  { ord with
    toDecidableEq := instDecidableEqProd
    compare_eq_compareOfLessAndEq := by
      intro a b
      have h := ord.compare_eq_compareOfLessAndEq a b
      rw [show ord.toDecidableEq = instDecidableEqProd from Subsingleton.elim _ _] at h
      exact h }

/-- Level `k-1` is the last level with the fractional optimum. -/
theorem standard_levels (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    let p := 2*k+1
    let val := fun y : Finset (Edge (City p)) → ℝ =>
      objective CombGap.cost (projection y)
    (∀ y, Feasible t y → 4 * (p : ℝ) ≤ val y) ∧
    ((∃ y, Feasible t y ∧ val y = 4 * (p : ℝ)) ↔ t < k) ∧
    (∃ y, Feasible t y ∧ val y = 4 * (p : ℝ) + 1) ∧
    (p-2 ≤ t → ∀ y, Feasible t y → 4 * (p : ℝ) + 1 ≤ val y) := by
  intro p val
  have ho : Odd (Fintype.card (Fin p)) := ⟨k,Fintype.card_fin _⟩
  have hn : 3 ≤ Fintype.card (Fin p) := by rw [Fintype.card_fin]; dsimp [p]; omega
  have h := PrismRank.levels ho hn t
  simp only [Fintype.card_fin] at h
  obtain ⟨lower,iffval,⟨m,hm,hmv⟩,upper,_⟩ := h
  refine ⟨?_,?_,⟨ofOrdered t m,of_signed hm,?_⟩,?_⟩
  · intro y hy
    unfold val
    rw [← SALifting.objective_orderedMoment]
    exact lower _ (SALifting.to_signed hy)
  · exact (SAEquivalence.exists_feasible_iff_exists_signed
      (fun x : City p → City p → ℝ => objective CombGap.cost x = 4 * (p : ℝ))).trans
        (iffval.trans (by dsimp [p]; omega))
  · unfold val
    rw [objective_ofOrdered hm]
    exact hmv
  · intro ht y hy
    unfold val
    rw [← SALifting.objective_orderedMoment]
    exact upper ht _ (SALifting.to_signed hy)

/-- One family has a quadratic exact algorithm and a linear Sherali–Adams lower bound.
The two results use the same symmetric metric and the same vertex labels. -/
theorem simultaneous (k : ℕ) (hk : 3 ≤ k) :
    let p := 2*k+1
    let n := Fintype.card (City p)
    let r : City p := (0,false)
    let l := tour (2*k)
    let c : City p → City p → ℝ := CombGap.cost
    let steps := 9*p^2+3*p+3
    n = 4*k+2 ∧ n ≤ 8*(k-1) ∧
    (∀ a b, c a b = c b a) ∧ (∀ a b d, c a d ≤ c a b + c b d) ∧
    (input p).length = 2*n^2+p+1 ∧ steps ≤ 4*n^2 ∧
    tick^[steps] (some (TM2.init 0 (input p))) = some (terminal (encode (r :: l))) ∧
    tick (some (terminal (encode (r :: l)))) = none ∧
    IsTour r l ∧ pathCost c r l r = 4 * (p : ℝ) + 1 ∧
    (∀ a s, IsTour a s → pathCost c r l r ≤ pathCost c a s a) ∧
    (∀ t (P : (City p → City p → ℝ) → Prop),
      (∃ y, Feasible t y ∧ P (projection y)) ↔
        ∃ m, LiftedSubtour.Signed t m ∧ P (fun i j => m {(i,j)})) ∧
    (∀ t, (∃ y : Finset (Edge (City p)) → ℝ, Feasible t y ∧
        objective c (projection y) = 4 * (p : ℝ)) ↔ t < k) ∧
    (∀ t, ∀ y : Finset (Edge (City p)) → ℝ, Feasible t y →
        4 * (p : ℝ) ≤ objective c (projection y)) ∧
    (∃ y : Finset (Edge (City p)) → ℝ, Feasible (k-1) y ∧
        objective c (projection y) + 1 = pathCost c r l r) := by
  intro p n r l c steps
  have hn : n = p*2 := by simp [n,City]
  obtain ⟨hr,hhalt⟩ := print_tour (2*k)
  obtain ⟨ht,he,hmin⟩ := tour_spec k (by omega)
  have hs := standard_levels k (by omega)
  obtain ⟨y,hy,hyv⟩ := (hs (k-1)).2.1.mpr (by omega)
  refine ⟨by dsimp [p] at hn; omega,by dsimp [p] at hn; omega,
    CombGap.symm,CombGap.triangle,?_,?_,hr,hhalt,ht,he,hmin,
    fun _ => SAEquivalence.exists_feasible_iff_exists_signed,
    fun t => (hs t).2.1,fun t => (hs t).1,⟨y,hy,?_⟩⟩
  · simp only [input,List.length_append,unary,List.length_replicate,List.length_cons,
      table_length,hn]
    ring
  · dsimp [steps]
    rw [hn]
    have : 1 ≤ p := Nat.succ_pos _
    nlinarith
  · exact (congrArg (· + 1) hyv).trans he.symm

#guard encode ((0,false) :: tour 6) == answer 7
#print axioms print_tour
#print axioms tour_spec
#print axioms standard_levels
#print axioms simultaneous

end PrismAlgorithm
