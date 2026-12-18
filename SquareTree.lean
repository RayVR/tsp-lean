import GraphBoundary
import BridgeExchange
import Mathlib.Data.Fintype.BigOperators

/-!
# A connected choice of pairs in a system of squares

Each label occurs at two corners. A row is a direct pair of corners.
Use the two columns in place of the two rows at each switch of a minimal set.
If the selected pairs fail to connect the labels, two cuts give an odd crossing count.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I]

def squareEnds (k : V → Bool → Bool → I) (s : V → Bool) :
    V × Bool → I × I := fun u ↦
  if s u.1 then
    (k u.1 false u.2, k u.1 true u.2)
  else
    (k u.1 u.2 false, k u.1 u.2 true)

def SquareJoined (k : V → Bool → Bool → I) (W : Finset V) : Prop :=
  ∀ f : I → Bool,
    (∀ v j, f (k v j false) = f (k v j true)) →
    (∀ v ∈ W, f (k v false false) = f (k v true false)) →
    ∀ i j, f i = f j

private theorem and_square_one (A B C D a b c d : Bool)
    (hAB : A = B) (hCD : C = D) (hAC : A ≠ C)
    (hac : a = c) (hbd : b = d) (hab : a ≠ b) :
    jump (A && a) (B && b) + jump (C && c) (D && d) = 1 := by
  subst B
  subst D
  subst c
  subst d
  cases A <;> cases C <;> cases a <;> cases b <;> simp_all [jump]

omit [DecidableEq V] [DecidableEq I] in
private theorem square_crossing_even (k : V → Bool → Bool → I)
    (h : ∀ w : I → ℕ, (∑ v, ∑ a, ∑ b, w (k v a b)) = 2 * ∑ i, w i)
    (s : V → Bool) (f : I → Bool) :
    Even (∑ u, jump (f (squareEnds k s u).1) (f (squareEnds k s u).2)) := by
  let w : I → ℕ := fun i ↦ if f i then 1 else 0
  have hall := h w
  have hend :
      (∑ u, (w (squareEnds k s u).1 + w (squareEnds k s u).2)) =
        ∑ v, ∑ a, ∑ b, w (k v a b) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro v _
    cases hsv : s v <;> simp [squareEnds, hsv, Fintype.sum_bool] <;> omega
  have hsplit :
      (∑ u, (w (squareEnds k s u).1 + w (squareEnds k s u).2)) =
        2 * (∑ u, if f (squareEnds k s u).1 && f (squareEnds k s u).2 then 1 else 0) +
          ∑ u, jump (f (squareEnds k s u).1) (f (squareEnds k s u).2) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    change (if f (squareEnds k s u).1 then 1 else 0) +
        (if f (squareEnds k s u).2 then 1 else 0) = _
    cases f (squareEnds k s u).1 <;> cases f (squareEnds k s u).2 <;> simp [jump]
  rw [Nat.even_iff]
  omega

omit [DecidableEq I] in
/-- A minimal set of switches connects all labels with only the selected pairs. -/
theorem square_tree
    (k : V → Bool → Bool → I)
    (hcount : ∀ w : I → ℕ,
      (∑ v, ∑ a, ∑ b, w (k v a b)) = 2 * ∑ i, w i)
    (W : Finset V) (hW : SquareJoined k W) :
    ∃ P : Finset V, P ⊆ W ∧ SquareJoined k P ∧
      Connected (squareEnds k (fun v ↦ decide (v ∈ P))) Finset.univ := by
  classical
  let choices : Finset (Finset V) :=
    Finset.univ.filter fun P ↦ P ⊆ W ∧ SquareJoined k P
  have hWmem : W ∈ choices := by simp [choices, hW]
  obtain ⟨P, hPmem, hmin⟩ :=
    exists_min_image choices Finset.card ⟨W, hWmem⟩
  have hP : P ⊆ W ∧ SquareJoined k P := by
    simpa [choices] using hPmem
  refine ⟨P, hP.1, hP.2, ?_⟩
  intro g hg i j
  have hgsel : ∀ u, g (squareEnds k (fun v ↦ decide (v ∈ P)) u).1 =
      g (squareEnds k (fun v ↦ decide (v ∈ P)) u).2 :=
    fun u ↦ hg u (Finset.mem_univ u)
  by_contra hij
  have hnotrow : ¬ ∀ v b, g (k v b false) = g (k v b true) := by
    intro hrow
    apply hij
    apply hP.2 g hrow
    intro v hv
    simpa [squareEnds, hv] using hgsel (v, false)
  push_neg at hnotrow
  obtain ⟨v, b, hgb⟩ := hnotrow
  have hvP : v ∈ P := by
    by_contra hv
    exact hgb (by simpa [squareEnds, hv] using hgsel (v, b))
  have hg₀ : g (k v false false) = g (k v true false) := by
    simpa [squareEnds, hvP] using hgsel (v, false)
  have hg₁ : g (k v false true) = g (k v true true) := by
    simpa [squareEnds, hvP] using hgsel (v, true)
  have hgdiff : g (k v false false) ≠ g (k v false true) := by
    cases b
    · exact hgb
    · intro heq
      exact hgb (hg₀.symm.trans (heq.trans hg₁))
  have hnotjoined : ¬ SquareJoined k (P.erase v) := by
    intro herase
    have herase_mem : P.erase v ∈ choices := by
      simp only [choices, mem_filter, mem_univ, true_and]
      exact ⟨(Finset.erase_subset v P).trans hP.1, herase⟩
    exact (not_lt_of_ge (hmin _ herase_mem)) (Finset.card_erase_lt_of_mem hvP)
  simp only [SquareJoined] at hnotjoined
  push_neg at hnotjoined
  obtain ⟨f, hfrow, hfcol, x, y, hfxy⟩ := hnotjoined
  have hfcolv : f (k v false false) ≠ f (k v true false) := by
    intro heq
    exact hfxy (hP.2 f hfrow (fun z hz ↦ by
      by_cases hzv : z = v
      · simpa [hzv] using heq
      · exact hfcol z (Finset.mem_erase.mpr ⟨hzv, hz⟩)) x y)
  let selected : V → Bool := fun z ↦ decide (z ∈ P.erase v)
  have hfsel : ∀ u, f (squareEnds k selected u).1 = f (squareEnds k selected u).2 := by
    rintro ⟨z, b⟩
    by_cases hz : z ∈ P.erase v
    · cases b
      · simpa [squareEnds, selected,hz,-mem_erase] using hfcol z hz
      · have h₀ := hfrow z false
        have h₁ := hfrow z true
        simpa [squareEnds, selected,hz,-mem_erase] using h₀.symm.trans ((hfcol z hz).trans h₁)
    · simpa [squareEnds, selected,hz,-mem_erase] using hfrow z b
  let both : I → Bool := fun z ↦ f z && g z
  have hlocal :
      ∑ b, jump (both (squareEnds k selected (v, b)).1)
        (both (squareEnds k selected (v, b)).2) = 1 := by
    have hone := and_square_one
      (f (k v false false)) (f (k v false true))
      (f (k v true false)) (f (k v true true))
      (g (k v false false)) (g (k v false true))
      (g (k v true false)) (g (k v true true))
      (hfrow v false) (hfrow v true) hfcolv hg₀ hg₁ hgdiff
    simpa [Fintype.sum_bool, selected, squareEnds, both, add_comm] using hone
  have htotal :
      (∑ u, jump (both (squareEnds k selected u).1)
        (both (squareEnds k selected u).2)) = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ z, ∑ b, jump (both (squareEnds k selected (z, b)).1)
          (both (squareEnds k selected (z, b)).2)) =
          ∑ z, if z = v then 1 else 0 := by
        apply sum_congr rfl
        intro z _
        by_cases hzv : z = v
        · subst z
          simpa using hlocal
        · have hsame : z ∈ P.erase v ↔ z ∈ P := by simp [hzv]
          have hgother (b : Bool) :
              g (squareEnds k selected (z, b)).1 =
                g (squareEnds k selected (z, b)).2 := by
            simpa only [squareEnds, selected,hsame] using hgsel (z, b)
          have hboth (b : Bool) :
              both (squareEnds k selected (z, b)).1 =
                both (squareEnds k selected (z, b)).2 :=
            congrArg₂ (fun p q ↦ p && q) (hfsel (z, b)) (hgother b)
          rw [Fintype.sum_bool, hboth false, hboth true]
          simp [hzv, jump]
      _ = 1 := by simp [eq_comm]
  have heven := square_crossing_even k hcount selected both
  rw [htotal] at heven
  rcases heven with ⟨n, hn⟩
  omega

#print axioms square_tree

end

end RailBridge
