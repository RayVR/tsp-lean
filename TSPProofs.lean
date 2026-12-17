import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

open scoped BigOperators

namespace TSPProofs

variable {V : Type*}

/-- Edge costs whose change is the sum of one potential at each endpoint. -/
def reweight (d : V → V → ℚ) (p : V → ℚ) : V → V → ℚ :=
  fun x y => d x y + p x + p y

/-- A successor permutation models a cycle cover. A Hamiltonian tour is the
single-orbit case. The following cost identity holds for every cover. -/
def coverCost [Fintype V] (d : V → V → ℚ) (s : Equiv.Perm V) : ℚ :=
  ∑ v, d v (s v)

theorem coverCost_reweight [Fintype V]
    (d : V → V → ℚ) (p : V → ℚ) (s : Equiv.Perm V) :
    coverCost (reweight d p) s = coverCost d s + 2 * ∑ v, p v := by
  have hsum : (∑ v : V, p (s v)) = ∑ v : V, p v :=
    s.bijective.sum_comp p
  simp only [coverCost, reweight, Finset.sum_add_distrib, hsum]
  ring

theorem coverCost_gap_reweight [Fintype V]
    (d : V → V → ℚ) (p : V → ℚ) (s t : Equiv.Perm V) :
    coverCost (reweight d p) s - coverCost (reweight d p) t =
      coverCost d s - coverCost d t := by
  rw [coverCost_reweight, coverCost_reweight]
  ring

/-- Equality of the two sums of edges exchanged by a two-edge switch. -/
def SwitchBalanced (d : V → V → ℚ) : Prop :=
  ∀ i j k l : V, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    d i j + d k l = d i k + d j l

/-- Over three or more vertices, balanced switches force a vertex potential.
Diagonal entries have no role in simple undirected tours. -/
theorem potential_of_switchBalanced (d : V → V → ℚ)
    (hsym : ∀ x y, d x y = d y x) (hquad : SwitchBalanced d)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : V → ℚ, ∀ x y : V, x ≠ y → d x y = p x + p y := by
  classical
  let q : V → V → ℚ := fun x y => d x y - d x a - d y a
  have q_symm (x y : V) : q x y = q y x := by
    dsimp [q]
    linarith only [hsym x y]
  have row_eq {x y z : V} (hxa : x ≠ a) (hya : y ≠ a) (hza : z ≠ a)
      (hxy : x ≠ y) (hxz : x ≠ z) : q x y = q x z := by
    by_cases hyz : y = z
    · subst z
      rfl
    · dsimp [q]
      linarith only [hquad x y z a hxy hxz hxa hyz hya hza]
  have row_b (z : V) (hza : z ≠ a) (hzb : z ≠ b) : q b z = q b c :=
    row_eq (Ne.symm hab) hza (Ne.symm hac) (Ne.symm hzb) hbc
  have hconstant {x y : V} (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y) :
      q x y = q b c := by
    by_cases hxb : x = b
    · subst x
      exact row_b y hya (Ne.symm hxy)
    · by_cases hyb : y = b
      · subst y
        exact (q_symm x b).trans (row_b x hxa hxb)
      · calc
          q x y = q x b := row_eq hxa hya (Ne.symm hab) hxy hxb
          _ = q b x := q_symm x b
          _ = q b c := row_b x hxa hxb
  let p : V → ℚ := fun x => if x = a then -(q b c) / 2 else d x a + q b c / 2
  refine ⟨p, ?_⟩
  intro x y hxy
  by_cases hxa : x = a
  · subst x
    simp only [p, if_pos rfl, if_neg (Ne.symm hxy)]
    linarith only [hsym a y]
  · by_cases hya : y = a
    · subst y
      simp only [p, if_neg hxa, if_pos rfl]
      ring
    · have h := hconstant hxa hya hxy
      dsimp [q] at h
      simp only [p, if_neg hxa, if_neg hya]
      linarith only [h]

theorem switchBalanced_of_potential (d : V → V → ℚ)
    (p : V → ℚ) (h : ∀ x y : V, x ≠ y → d x y = p x + p y) :
    SwitchBalanced d := by
  intro i j k l hij hik _ _ hjl hkl
  rw [h i j hij, h k l hkl, h i k hik, h j l hjl]
  ring

/-- The potential is unique when there are three distinct vertices. -/
theorem potential_unique (p q : V → ℚ) (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x y : V, x ≠ y → p x + p y = q x + q y) : p = q := by
  have ha : p a = q a := by
    linarith only [h a b hab, h a c hac, h b c hbc]
  funext x
  by_cases hxa : x = a
  · simpa only [hxa] using ha
  · linarith only [ha, h x a hxa]

#print axioms coverCost_gap_reweight
#print axioms potential_of_switchBalanced
#print axioms potential_unique

/-- A uniform off-diagonal shift gives a triangle-inequality representative
for a bounded symmetric cost matrix. This permits distinct zero distances. -/
def metricRepresentative [DecidableEq V] (d : V → V → ℚ) (M : ℚ) (x y : V) : ℚ :=
  if x = y then 0 else d x y + 3 * M

theorem metricRepresentative_nonneg [DecidableEq V] (d : V → V → ℚ)
    (M : ℚ) (hM : 0 ≤ M) (hlo : ∀ x y, -M ≤ d x y) (x y : V) :
    0 ≤ metricRepresentative d M x y := by
  by_cases hxy : x = y
  · simp [metricRepresentative, hxy]
  · simp only [metricRepresentative, if_neg hxy]
    linarith only [hM, hlo x y]

theorem metricRepresentative_triangle [DecidableEq V] (d : V → V → ℚ)
    (M : ℚ) (hM : 0 ≤ M) (hlo : ∀ x y, -M ≤ d x y)
    (hhi : ∀ x y, d x y ≤ M) (x y z : V) :
    metricRepresentative d M x z ≤
      metricRepresentative d M x y + metricRepresentative d M y z := by
  by_cases hxz : x = z
  · rw [show metricRepresentative d M x z = 0 by simp [metricRepresentative, hxz]]
    exact add_nonneg (metricRepresentative_nonneg d M hM hlo x y)
      (metricRepresentative_nonneg d M hM hlo y z)
  · by_cases hxy : x = y
    · subst y
      simp [metricRepresentative]
    · by_cases hyz : y = z
      · subst z
        simp [metricRepresentative]
      · simp only [metricRepresentative, if_neg hxz, if_neg hxy, if_neg hyz]
        linarith only [hhi x z, hlo x y, hlo y z]

theorem metricRepresentative_gap [DecidableEq V] [Fintype V]
    (d : V → V → ℚ) (M : ℚ) (s t : Equiv.Perm V)
    (hs : ∀ v : V, s v ≠ v) (ht : ∀ v : V, t v ≠ v) :
    coverCost (metricRepresentative d M) s - coverCost (metricRepresentative d M) t =
      coverCost d s - coverCost d t := by
  have hrewrite (u : Equiv.Perm V) (hu : ∀ v : V, u v ≠ v) :
      coverCost (metricRepresentative d M) u =
        coverCost (reweight d (fun _ => 3 * M / 2)) u := by
    unfold coverCost
    apply Finset.sum_congr rfl
    intro v _
    simp only [metricRepresentative, reweight, if_neg (Ne.symm (hu v))]
    ring
  rw [hrewrite s hs, hrewrite t ht, coverCost_gap_reweight]

#print axioms metricRepresentative_triangle
#print axioms metricRepresentative_gap

end TSPProofs

