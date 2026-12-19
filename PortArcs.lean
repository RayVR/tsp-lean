import MatchSwitch
import FundamentalTable
import BudgetCuts
import WalkBudgetTours

/-!
# One omitted arc in each cycle

The set `B` specifies the endpoints of the unit edges that connect the cycles.
These edges occur in each walk. A side starts at `i` and ends at `R i`.
The value `s i = true` means that the walk omits this side.
-/

namespace PortArcs

open Finset FundamentalMatch

variable {V : Type} [DecidableEq V]

/-- The selected unit edges must connect the graph of cycles. -/
structure Core (R : Equiv.Perm V) (M : V → V) (B : Finset V) : Prop where
  paired : ∀ i, i ∈ B ↔ M i ∈ B
  connected : ∀ g : V → Bool, Invariant R g → (∀ i ∈ B, g i = g (M i)) → GloballyConstant g

/-- The omitted sides have at most one start on each cycle.
The two ends of a unit edge in the core have the same number of omitted sides.
Each other unit edge has at most one endpoint in the interior of an omitted arc. -/
structure Omission (R : Equiv.Perm V) (M : V → V) (B : Finset V) (s : V → Bool) : Prop where
  start : ∀ i j, R.SameCycle i j → s (R.symm i) = false → s i = true →
    s (R.symm j) = false → s j = true → i = j
  marked : ∀ i ∈ B, s (R.symm i) = false ∨ s i = false
  equal : ∀ i ∈ B, (s i = true ∨ s (R.symm i) = true) ↔
    (s (M i) = true ∨ s (R.symm (M i)) = true)
  other : ∀ i ∉ B, s (R.symm i) = s i ∧ (s i = false ∨ s (M i) = false)

/-- The number of copies of the unit edge at `i`. -/
def copies (R : Equiv.Perm V) (M : V → V) (B : Finset V) (s : V → Bool) (i : V) : ℕ :=
  if i ∈ B then
    if s i ∨ s (R.symm i) then 1 else 2
  else if s i ∨ s (M i) then 2 else 0

/-- The walk uses each side that remains and the specified copies of each unit edge. -/
def walk (R : Equiv.Perm V) (M : V → V) (B : Finset V) (s : V → Bool) (i j : V) : ℕ :=
  (if j = M i then copies R M B s i else 0) +
  (if j = R i then (if s i then 0 else 1) else 0) +
  (if j = R.symm i then (if s (R.symm i) then 0 else 1) else 0)

variable {R : Equiv.Perm V} {M : V → V} {B : Finset V} {s : V → Bool}

theorem Omission.copies_same (h : Omission R M B s) (hM : IsMatching M) (hB : Core R M B)
    (i : V) : copies R M B s i = copies R M B s (M i) := by
  by_cases hi : i ∈ B
  · simp only [copies,hi,(hB.paired i).mp hi,if_true,h.equal i hi]
  have hm := mt (hB.paired i).mpr hi
  simp only [copies,if_neg hi,if_neg hm,hM.1 i,or_comm]

theorem Omission.symm (h : Omission R M B s) (hM : IsMatching M) (hB : Core R M B)
    (i j : V) : walk R M B s i j = walk R M B s j i := by
  have ha : (if j = M i then copies R M B s i else 0) =
      (if i = M j then copies R M B s j else 0) := by
    by_cases h1 : j = M i
    · subst j; simp only [hM.1 i,if_true,h.copies_same hM hB i]
    have h2 : i ≠ M j := fun he => h1 (by rw [he,hM.1 j])
    simp [h1,h2]
  have hb (u v : V) : (if v = R u then (if s u then 0 else 1 : ℕ) else 0) =
      (if u = R.symm v then (if s (R.symm v) then 0 else 1) else 0) := by
    by_cases hv : v = R u
    · subst v; simp
    have hu : u ≠ R.symm v := fun he => hv (by rw [he,Equiv.apply_symm_apply])
    simp [hv,hu]
  unfold walk
  rw [ha,hb i j,hb j i]
  omega

theorem walk_diag (R : Equiv.Perm V) (hR : ∀ i, R i ≠ i) (hM : IsMatching M)
    (B : Finset V) (s : V → Bool) (i : V) : walk R M B s i i = 0 := by
  have hn : i ≠ R.symm i := fun he => hR i ((R.eq_symm_apply).mp he)
  simp [walk,Ne.symm (hM.2 i),Ne.symm (hR i),hn]

variable [Fintype V]

theorem Omission.even (h : Omission R M B s) (i : V) :
    Even (∑ j, walk R M B s i j) := by
  simp only [walk,sum_add_distrib,sum_ite_eq',mem_univ,if_true,Nat.even_iff]
  by_cases hi : i ∈ B
  · have hs := h.marked i hi
    simp only [copies,hi,if_true]
    cases ha : s i <;> cases hb : s (R.symm i) <;> simp_all
  have hs := (h.other i hi).1
  simp only [copies,if_neg hi,hs]
  cases s i <;> cases s (M i) <;> decide

omit [Fintype V] in
theorem half_symm (R : Equiv.Perm V) (hM : IsMatching M) (i j : V) :
    table M R R.symm (1/2) i j = table M R R.symm (1/2) j i := by
  have hm : j = M i ↔ i = M j := by
    constructor <;> intro h <;> rw [h,hM.1]
  have hf : j = R i ↔ i = R.symm j := by rw [Equiv.eq_symm_apply,eq_comm]
  have hb : j = R.symm i ↔ i = R j := by rw [Equiv.eq_symm_apply,eq_comm]
  simp only [table,hm,hf,hb]
  split_ifs <;> norm_num

omit [Fintype V] in
theorem half_entries (R : Equiv.Perm V) (M : V → V) (i j : V) :
    ∃ m : ℕ, 2 * table M R R.symm (1/2) i j = m := by
  refine ⟨(if j = M i then 2 else 0) + (if j = R i then 1 else 0) +
    (if j = R.symm i then 1 else 0),?_⟩
  unfold table
  split_ifs <;> norm_num

#print axioms Omission.even
#print axioms Omission.symm

end PortArcs
