import CertifiedSolver

namespace TourDecomposition
open Finset TreeBalance

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "Test" => Finset V → Finset V × Finset V → Bool

/-- Count all pairs of child entries. Include empty choices at leaves. -/
def candidateCount (q : V → V → ℚ) (r : V) (pass : Test) : BinTree V → ℕ
  | .leaf _ => (Fintype.card V + 1)^2
  | .node s t => candidateCount q r pass s + candidateCount q r pass t +
      (runTable q r pass s).card * (runTable q r pass t).card

theorem candidateCount_eq (q : V → V → ℚ) (r : V) (pass : Test)
    (A : Finset V → Finset (Finset V × Finset V)) (hp : ∀ C p, pass C p = true ↔ p ∈ A C)
    (t : BinTree V) :
    candidateCount q r pass t = trials (fun u v => (q u v : ℝ)) r A t := by
  induction t with
  | leaf v => simp only [candidateCount,trials]
  | node s t ihs iht =>
    rw [candidateCount,trials,ihs,iht,runTable_eq q r pass A hp,runTable_eq q r pass A hp]

theorem clog_bound {n : ℕ} (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ 2*n := by
  by_cases h : 1 < n
  · have he := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    calc
      _ ≤ 2 ^ ((Nat.clog 2 n).pred + 1) :=
        Nat.pow_le_pow_right (by decide) (by rw [Nat.pred_eq_sub_one]; omega)
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ he.le
  · rw [show n = 1 by omega,Nat.clog_of_right_le_one le_rfl]
    decide

/-- The computed tables and join counts have bounds with a fixed power of the city count.
The exception limit changes only the coefficient. -/
theorem optimize_bounds (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (B : Finset V → Finset V) {k : ℕ} (hk : ∀ P ∈ T.sides, (B P).card ≤ k)
    (q : V → V → ℚ) (r : V) :
    let n := Fintype.card V
    let M := stateFactor k * (2*n)^34
    let L := Nat.clog 2 n
    let t := T.buildRoot hT hu L (Nat.le_pow_clog (by decide) _)
    let pass := tests T.sides B t r L k
    (∀ s, (runTable q r pass s).card ≤ M) ∧
      candidateCount q r pass t ≤ (2*n-1) * (max (n+1) M)^2 := by
  intro n M L t pass
  let H := 3*L
  let a := t.code H
  let D := cellList T.sides B a H
  let A := fun C => portFilter a H D L (2*k) 2 (representative r C)
  have hp (C p) : pass C p = true ↔ p ∈ A C :=
    acceptPair_eq_true a D L k (representative r C) p
  have hn : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have hl : 2^L ≤ 2*n := clog_bound (Fintype.card_pos_iff.mpr ⟨r⟩)
  have hD : ∀ d j, (D d j).card ≤ 2*k := fun _ _ => boundaryList_size _ _ hk _
  let c := fun u v => (q u v : ℝ)
  have hM (s : BinTree V) : (table c r A s).card ≤ M := by
    apply port_table_card c r s a H D L k (representative r)
    intro x
    exact card_image_le.trans (key_count a H D 2 x hn hl le_rfl hD)
  obtain ⟨hd,ht,_⟩ := BinTree.buildRoot_spec T hT hu L hn
  constructor
  · intro s
    rw [runTable_eq q r pass A hp]
    exact hM s
  · rw [candidateCount_eq q r pass A hp]
    have he : t.leaves = univ := ht
    simpa only [he,card_univ] using trials_bound c r A M hM t hd

#print axioms candidateCount_eq
#print axioms optimize_bounds
end TourDecomposition
