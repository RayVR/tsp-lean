import CofinalCuts
import ReducedTrees
import TreeDiameter
import TreeMetric

/-!
# Stable large denominators

Reduced trees have finitely many price tables and rounded right sides. One
representative of each pair controls all sufficiently large denominators.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

private structure ReducedTree (V : Type) [Fintype V] [DecidableEq V] (r : V) where
  k : ℕ
  k_pos : 0 < k
  M : Multiset (Finset V)
  nonroot : ∀ S ∈ M, S.Nonempty ∧ r ∉ S
  laminar : ∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A
  even : ∀ a b, Even (lengthSum M a b)
  reduced : ∀ S, M.count S < 2 * k

private def priceCode {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (r : V) (w : ReducedTree V r) :
    V → V → Fin (Fintype.card V) := fun a b =>
  ⟨halfDist w.M a b ⌈/⌉ w.k, by
    have hd := tree_diameter r w.M w.nonroot w.laminar w.reduced a b
    have hp := price_bound w.k_pos w.M a b (Fintype.card V - 1) hd
    omega⟩

private theorem rightCode_le {V : Type} [Fintype V] [DecidableEq V]
    {r : V} (w : ReducedTree V r) :
    w.M.card ⌈/⌉ w.k ≤ 2 * Fintype.card (Finset V) := by
  rw [ceilDiv_le_iff_le_mul w.k_pos]
  calc
    w.M.card = ∑ S ∈ w.M.toFinset, w.M.count S :=
      (Multiset.toFinset_sum_count_eq w.M).symm
    _ ≤ ∑ _S ∈ w.M.toFinset, 2 * w.k := by
      exact sum_le_sum fun S hS => Nat.le_of_lt (w.reduced S)
    _ = w.M.toFinset.card * (2 * w.k) := by simp
    _ ≤ Fintype.card (Finset V) * (2 * w.k) := by
      exact Nat.mul_le_mul_right _ (card_le_univ w.M.toFinset)
    _ = w.k * (2 * Fintype.card (Finset V)) := by ring

private def rightCode {V : Type} [Fintype V] [DecidableEq V]
    {r : V} (w : ReducedTree V r) : Fin (2 * Fintype.card (Finset V) + 1) :=
  ⟨w.M.card ⌈/⌉ w.k, by have := rightCode_le w; omega⟩

private abbrev TreeCode (V : Type) [Fintype V] :=
  (V → V → Fin (Fintype.card V)) × Fin (2 * Fintype.card (Finset V) + 1)

private def code {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {r : V} (w : ReducedTree V r) : TreeCode V :=
  (priceCode hn r w, rightCode w)

private def emptyTree {V : Type} [Fintype V] [DecidableEq V] (r : V) : ReducedTree V r where
  k := 1
  k_pos := by decide
  M := 0
  nonroot := by simp
  laminar := by simp
  even := by simp [lengthSum]
  reduced := by simp

/-- Above one finite threshold, one denominator describes the first closure. -/
theorem stable_denominators {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) :
    ∃ D : ℕ, ∀ d : ℕ, D < d → ∀ x : V → V → ℝ,
      SubtourFeasible x → (FirstClosure x ↔ Denominator d x) := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let pick : TreeCode V → ReducedTree V r := fun q =>
    if h : ∃ w : ReducedTree V r, code hn w = q then Classical.choose h else emptyTree r
  let D := ∑ q : TreeCode V, (pick q).k * (pick q).M.card
  refine ⟨D, ?_⟩
  intro d hd x hx
  constructor
  · intro hfirst
    exact (first_iff_denominators hx hn).mp hfirst d (by omega)
  · intro hden
    apply (first_iff_denominators hx hn).mpr
    intro k hk
    apply (reduced_iff hx hn hk r).mpr
    intro M hm hlam he hcount
    let w : ReducedTree V r :=
      ⟨k, hk, M, hm, hlam, he, hcount⟩
    let q : TreeCode V := code hn w
    have hrep : ∃ u : ReducedTree V r, code hn u = q := ⟨w, rfl⟩
    have hpick : code hn (pick q) = q := by
      dsimp [pick]
      rw [dif_pos hrep]
      exact Classical.choose_spec hrep
    have hterm : (pick q).k * (pick q).M.card ≤ D := by
      dsimp [D]
      exact Finset.single_le_sum
        (f := fun z : TreeCode V => (pick z).k * (pick z).M.card)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ q)
    have hlarge : (pick q).k * (pick q).M.card < d := lt_of_le_of_lt hterm hd
    have hproper : ∀ S ∈ (pick q).M, S.Nonempty ∧ S ≠ univ := by
      intro S hS
      have hs := (pick q).nonroot S hS
      refine ⟨hs.1, fun hU => ?_⟩
      exact hs.2 (hU.symm ▸ mem_univ r)
    have hselected := tree_transfer hx hn (pick q).M hproper (pick q).even
      (pick q).k_pos hlarge hden
    have hright : (pick q).M.card ⌈/⌉ (pick q).k = M.card ⌈/⌉ k := by
      have hq := congrArg (fun z : TreeCode V => z.2.val) hpick
      exact hq
    have hprice : treePrice (pick q).M (pick q).k = treePrice M k := by
      funext a b
      have hq := congrArg (fun z : TreeCode V => (z.1 a b).val) hpick
      change halfDist (pick q).M a b ⌈/⌉ (pick q).k = halfDist M a b ⌈/⌉ k at hq
      unfold treePrice
      exact_mod_cast hq
    rw [hright, hprice] at hselected
    exact hselected

#print axioms stable_denominators

end

end HalfCuts
