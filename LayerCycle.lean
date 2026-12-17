import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# Layered permutation maps

This file gives a layered permutation on a product of a base type and cyclic layers.
Each step moves to the next layer and uses a base permutation on selected layers.
A step from the last layer to layer zero uses a second base permutation.
-/

namespace DirectedGap

/-- The layered map on `E × Fin L` for permutations `σ` and `π` and the set `S`. -/
def layered {E : Type} {L : ℕ} [NeZero L] (σ π : Equiv.Perm E) (S : Finset (Fin L))
    (v : E × Fin L) : E × Fin L :=
  ((if v.2 + 1 = 0 then σ else 1) ((if v.2 ∈ S then π else 1) v.1), v.2 + 1)

/-- The layered map is a bijection. -/
theorem layered_bijective {E : Type} {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (S : Finset (Fin L)) :
    Function.Bijective (layered σ π S) := by
  refine Function.bijective_iff_has_inverse.mpr ?_
  refine ⟨fun w =>
    ((if w.2 - 1 ∈ S then π else 1)⁻¹ ((if w.2 = 0 then σ else 1)⁻¹ w.1), w.2 - 1), ?_, ?_⟩
  · intro v
    ext
    · simp only [layered, add_sub_cancel_right, Equiv.Perm.inv_apply_self]
    · simp only [layered, add_sub_cancel_right]
  · intro w
    ext
    · simp only [layered, sub_add_cancel, Equiv.Perm.apply_inv_self]
    · simp only [layered, sub_add_cancel]

private def prefixCount {L : ℕ} (S : Finset (Fin L)) (k : ℕ) : ℕ :=
  (S.filter (fun i : Fin L => i.val < k)).card

private lemma prefixCount_zero {L : ℕ} (S : Finset (Fin L)) :
    prefixCount S 0 = 0 := by
  simp [prefixCount]

private lemma prefixCount_self {L : ℕ} (S : Finset (Fin L)) :
    prefixCount S L = S.card := by
  have h : S.filter (fun i : Fin L => i.val < L) = S := by
    ext i
    simp [i.isLt]
  simp [prefixCount, h]

private lemma prefixCount_succ {L : ℕ} [NeZero L] (S : Finset (Fin L)) {k : ℕ} (hk : k < L) :
    prefixCount S (k + 1) = prefixCount S k + if (k : Fin L) ∈ S then 1 else 0 := by
  have hval : ((k : Fin L)).val = k := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
  by_cases hmem : (k : Fin L) ∈ S
  · have hfilter :
        S.filter (fun i : Fin L => i.val < k + 1) =
          insert (k : Fin L) (S.filter (fun i : Fin L => i.val < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hiS, hilt⟩
        by_cases heq : i.val = k
        · left
          exact Fin.ext (heq.trans hval.symm)
        · right
          exact ⟨hiS, by omega⟩
      · intro hi
        rcases hi with rfl | ⟨hiS, hilt⟩
        · exact ⟨hmem, by omega⟩
        · exact ⟨hiS, by omega⟩
    have hnot : (k : Fin L) ∉ S.filter (fun i : Fin L => i.val < k) := by
      simp [hval]
    simp [prefixCount, hfilter, hnot, hmem]
  · have hfilter :
        S.filter (fun i : Fin L => i.val < k + 1) = S.filter (fun i : Fin L => i.val < k) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hiS, hilt⟩
        refine ⟨hiS, ?_⟩
        by_cases heq : i.val = k
        · exfalso
          exact hmem ((Fin.ext (heq.trans hval.symm)) ▸ hiS)
        · omega
      · intro ⟨hiS, hilt⟩
        exact ⟨hiS, by omega⟩
    simp [prefixCount, hfilter, hmem]

private lemma fin_natCast_add_one_eq_zero_iff {L : ℕ} [NeZero L] {k : ℕ} (hk : k < L) :
    ((k : Fin L) + 1 = 0) ↔ k + 1 = L := by
  have hcast : ((k : Fin L) + 1) = ((k + 1 : ℕ) : Fin L) := by
    simp [Nat.cast_add]
  rw [hcast, Fin.ext_iff, Fin.val_natCast, Fin.val_zero]
  by_cases heq : k + 1 = L
  · simp [heq]
  · have hlt : k + 1 < L := by omega
    simp [Nat.mod_eq_of_lt hlt, heq]

private lemma layered_prefix {E : Type} {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (S : Finset (Fin L))
    (x : E × Fin L → Bool) (h : ∀ v, x (layered σ π S v) = x v) :
    ∀ k, k ≤ L → ∀ e,
      x ((if k = L then σ else 1) ((π ^ prefixCount S k) e), (k : Fin L)) = x (e, 0) := by
  intro k
  induction k with
  | zero =>
    intro _ e
    have hne : (0 : ℕ) ≠ L := Ne.symm (NeZero.ne L)
    simp [hne, prefixCount_zero]
  | succ k ih =>
    intro hk e
    have hk_lt : k < L := by omega
    have hk_ne : k ≠ L := by omega
    have hprev : x ((π ^ prefixCount S k) e, (k : Fin L)) = x (e, 0) := by
      simpa [hk_ne] using ih (by omega) e
    have hstep := h ((π ^ prefixCount S k) e, (k : Fin L))
    have hcast : ((k : Fin L) + 1) = ((k + 1 : ℕ) : Fin L) := by
      simp [Nat.cast_add]
    have hwrap : ((k : Fin L) + 1 = 0) ↔ k + 1 = L :=
      fin_natCast_add_one_eq_zero_iff hk_lt
    have hinner :
        (if (k : Fin L) ∈ S then π else 1) ((π ^ prefixCount S k) e) =
          (π ^ prefixCount S (k + 1)) e := by
      rw [prefixCount_succ S hk_lt]
      by_cases hmem : (k : Fin L) ∈ S
      · simp [hmem, pow_succ', Equiv.Perm.mul_apply]
      · simp [hmem]
    have hpoint :
        layered σ π S ((π ^ prefixCount S k) e, (k : Fin L)) =
          ((if k + 1 = L then σ else 1) ((π ^ prefixCount S (k + 1)) e), ((k + 1 : ℕ) : Fin L)) := by
      simp only [layered, hwrap, hinner]
      rw [hcast]
    rw [hpoint] at hstep
    exact hstep.trans hprev

/-- An invariant Boolean function keeps its value across the return map and is constant when layer zero is constant. -/
theorem layered_invariant {E : Type} {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (S : Finset (Fin L))
    (x : E × Fin L → Bool) (h : ∀ v, x (layered σ π S v) = x v) :
    (∀ e, x (σ ((π ^ S.card) e), 0) = x (e, 0)) ∧
      ((∀ e f, x (e, 0) = x (f, 0)) → ∀ u v, x u = x v) := by
  constructor
  · intro e
    have hL := layered_prefix σ π S x h L le_rfl e
    simpa [prefixCount_self, Fin.natCast_self] using hL
  · intro h0 u v
    have hred : ∀ w : E × Fin L, ∃ e : E, x w = x (e, 0) := by
      intro ⟨e, j⟩
      refine ⟨(π ^ prefixCount S j.val)⁻¹ e, ?_⟩
      have hj := layered_prefix σ π S x h j.val (le_of_lt j.isLt) ((π ^ prefixCount S j.val)⁻¹ e)
      have hne : j.val ≠ L := ne_of_lt j.isLt
      have hcast : ((j.val : ℕ) : Fin L) = j := Fin.cast_val_eq_self j
      simpa [hne, hcast, Equiv.Perm.apply_inv_self] using hj
    obtain ⟨eu, hu⟩ := hred u
    obtain ⟨ev, hv⟩ := hred v
    rw [hu, hv, h0 eu ev]

/-- For empty `S`, an invariant Boolean function is constant across layers. -/
theorem layered_invariant_empty {E : Type} {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (x : E × Fin L → Bool)
    (h : ∀ v, x (layered σ π ∅ v) = x v) :
    ∀ e j, x (e, j) = x (e, 0) := by
  intro e j
  have hj := layered_prefix σ π ∅ x h j.val (le_of_lt j.isLt) e
  have hne : j.val ≠ L := ne_of_lt j.isLt
  have hcast : ((j.val : ℕ) : Fin L) = j := Fin.cast_val_eq_self j
  simpa [hne, hcast, prefixCount] using hj

theorem layered_ne_self {E : Type} {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (σ π : Equiv.Perm E) (S : Finset (Fin L)) (u : E × Fin L) :
    layered σ π S u ≠ u := by
  letI : Nontrivial (Fin L) := Fin.nontrivial_iff_two_le.mpr hL
  intro h
  have hsnd := congrArg Prod.snd h
  change u.2 + 1 = u.2 at hsnd
  have hone : (1 : Fin L) = 0 := by
    apply add_left_cancel (a := u.2)
    rw [add_zero]
    exact hsnd
  exact one_ne_zero hone

#print axioms layered_bijective
#print axioms layered_invariant
#print axioms layered_invariant_empty

end DirectedGap
