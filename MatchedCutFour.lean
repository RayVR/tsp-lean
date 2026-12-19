import MatchedTours

/-!
# Three-edge cuts and matching covers

Each perfect matching crosses a cut of size three an odd number of times.
In an exact cover each matching uses one edge of such a cut.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem matching_cut_parity {R : Equiv.Perm (I × Bool)}
    {D : Finset I} (hD : Matching R D)
    {f : I × Bool → Bool} (hf : ∀ p, f p = f (R p)) :
    ((univ.filter fun i => f (i, false) ≠ f (i, true)).card : ZMod 2) =
      (((univ.filter fun i => f (i, false) ≠ f (i, true)).filter
        fun i => i ∈ D).card : ZMod 2) := by
  let z : I × Bool → ZMod 2 := fun p => if f p then 1 else 0
  have hz (p : I × Bool) : z p = z (R p) := by simp only [z, hf p]
  have hp (p : I × Bool) :
      z p = (if p.1 ∈ D then z p else 0) +
        (if (R p).1 ∈ D then z p else 0) +
        (if (R (R p)).1 ∈ D then z p else 0) := by
    have hm := hD p
    unfold Hits at hm
    by_cases h₀ : p.1 ∈ D <;> by_cases h₁ : (R p).1 ∈ D <;>
      by_cases h₂ : (R (R p)).1 ∈ D <;> simp_all
  let a : ZMod 2 := ∑ p : I × Bool, if p.1 ∈ D then z p else 0
  have h₁ : (∑ p : I × Bool, if (R p).1 ∈ D then z p else 0) = a := by
    calc
      _ = ∑ p : I × Bool, if (R p).1 ∈ D then z (R p) else 0 := by
        apply sum_congr rfl
        intro p _
        rw [← hz p]
      _ = a := by
        simpa only [a] using Equiv.sum_comp R (fun p => if p.1 ∈ D then z p else 0)
  have h₂ : (∑ p : I × Bool, if (R (R p)).1 ∈ D then z p else 0) = a := by
    calc
      _ = ∑ p : I × Bool, if (R (R p)).1 ∈ D then z (R (R p)) else 0 := by
        apply sum_congr rfl
        intro p _
        rw [hz p, hz (R p)]
      _ = a := by
        simpa only [a] using Equiv.sum_comp (R * R) (fun p => if p.1 ∈ D then z p else 0)
  have hsum : (∑ p : I × Bool, z p) = a := by
    calc
      _ = ∑ p : I × Bool,
          ((if p.1 ∈ D then z p else 0) +
            (if (R p).1 ∈ D then z p else 0) +
            (if (R (R p)).1 ∈ D then z p else 0)) := sum_congr rfl fun p _ => hp p
      _ = a + a + a := by
        rw [sum_add_distrib, sum_add_distrib, h₁, h₂]
      _ = a := by
        have htwo : ∀ x : ZMod 2, x + x = 0 := by decide
        rw [htwo, zero_add]
  have hall : (∑ p : I × Bool, z p) =
      ((univ.filter fun i => f (i, false) ≠ f (i, true)).card : ZMod 2) := by
    calc
      (∑ p : I × Bool, z p) = ∑ i : I, (z (i, false) + z (i, true)) := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        rw [Fintype.sum_bool, add_comm]
      _ = ∑ i : I, if f (i, false) ≠ f (i, true) then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        cases hfalse : f (i, false) <;> cases htrue : f (i, true) <;>
          (simp [z, hfalse, htrue]; try decide)
      _ = _ := by rw [sum_boole]
  have hselected : a =
      (((univ.filter fun i => f (i, false) ≠ f (i, true)).filter
        fun i => i ∈ D).card : ZMod 2) := by
    calc
      a = ∑ i : I,
          ((if i ∈ D then z (i, false) else 0) +
            if i ∈ D then z (i, true) else 0) := by
        simp only [a]
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        rw [Fintype.sum_bool, add_comm]
      _ = ∑ i : I,
          if f (i, false) ≠ f (i, true) ∧ i ∈ D then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ D <;> cases hfalse : f (i, false) <;>
          cases htrue : f (i, true) <;> (simp [z, hi, hfalse, htrue]; try decide)
      _ = _ := by
        rw [sum_boole]
        congr 2
        ext i
        simp [and_comm]
  rw [← hall, hsum, hselected]

theorem matched_cut_four {R : Equiv.Perm (I × Bool)}
    (hthree : ∀ f : I × Bool → Bool, PathSubtour.Nonconstant f →
      (∀ p, f p = f (R p)) →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    {k : ℕ} (D : Fin (3 * k) → Finset I)
    (hD : ∀ j, Matching R (D j))
    (hcover : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (j : Fin (3 * k)) (f : I × Bool → Bool) (hf : PathSubtour.Nonconstant f)
    (hfix : ∀ p, f p = f (R p))
    (hout : ∀ i, i ∉ D j → f (i, false) = f (i, true)) :
    4 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card := by
  let S := univ.filter fun i => f (i, false) ≠ f (i, true)
  have hS : 3 ≤ S.card := hthree f hf hfix
  by_contra hn
  change ¬4 ≤ S.card at hn
  have hScard : S.card = 3 := by omega
  have hsub : S ⊆ D j := by
    intro i hi
    by_cases hiD : i ∈ D j
    · exact hiD
    exact False.elim ((mem_filter.mp hi).2 (hout i hiD))
  have hodd (l : Fin (3 * k)) : Odd ((S.filter fun i => i ∈ D l).card) := by
    have hp := matching_cut_parity (hD l) hfix
    change (S.card : ZMod 2) = ((S.filter fun i => i ∈ D l).card : ZMod 2) at hp
    apply ZMod.eq_one_iff_odd.mp
    rw [← hp, hScard]
    decide
  have hpos (l : Fin (3 * k)) : 1 ≤ (S.filter fun i => i ∈ D l).card :=
    (hodd l).pos
  have htotal : (∑ l, (S.filter fun i => i ∈ D l).card) = 3 * k := by
    calc
      _ = ∑ l, ∑ i ∈ S, if i ∈ D l then 1 else 0 := by
        apply sum_congr rfl
        intro l _
        symm
        simpa using Finset.sum_boole (α := ℕ) (fun i => i ∈ D l) S
      _ = ∑ i ∈ S, ∑ l, if i ∈ D l then 1 else 0 := by
        rw [sum_comm]
      _ = ∑ i ∈ S, k := by
        apply sum_congr rfl
        intro i _
        simp [hcover i]
      _ = 3 * k := by simp [hScard]
  have hjcard : (S.filter fun i => i ∈ D j).card = 3 := by
    rw [filter_eq_self.mpr hsub, hScard]
  have hstrict : 3 * k + 2 ≤ ∑ l, (S.filter fun i => i ∈ D l).card := by
    have hjmem : j ∈ (univ : Finset (Fin (3 * k))) := mem_univ j
    have himprove := sum_lt_sum (s := univ) (fun l _ => hpos l)
      ⟨j, hjmem, by rw [hjcard]; omega⟩
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at himprove
    omega
  omega

#print axioms matched_cut_four

end

end RailBridge.Subdivision
