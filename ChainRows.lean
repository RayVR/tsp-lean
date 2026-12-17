import ChainMass
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Chain Row Identities

This file gives two row identities for `ChainMass.mass`.
The first identity gives the degree equation for a terminal endpoint.
The second identity gives the degree equation for a chain endpoint.
-/

namespace ChainMass

open Finset

private theorem coeff_succ_left {n j : ℕ} (hj : j ≤ n) :
    coeff (n + 1) j = 2 * ((n + 1 - j : ℕ) : ℝ) * coeff n j := by
  unfold coeff
  have hsub : n + 1 - j = n - j + 1 := by omega
  rw [hsub, prod_range_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem coeff_succ_succ (n j : ℕ) :
    coeff (n + 1) (j + 1) = -(2 * (j : ℝ) + 1) * coeff n j := by
  unfold coeff
  rw [Nat.succ_sub_succ, pow_succ, prod_range_succ]
  ring

private theorem prod_eq_zero_of_sum_lt_card {A : Type} (s : Finset A) (q : A → ℕ)
    (hq : ∑ i ∈ s, q i < s.card) :
    ∏ i ∈ s, (q i : ℝ) = 0 := by
  by_contra hprod
  have hle : s.card ≤ ∑ i ∈ s, q i := by
    calc
      s.card = ∑ _i ∈ s, 1 := by simp
      _ ≤ ∑ i ∈ s, q i := sum_le_sum fun i hi => by
        have hqi : q i ≠ 0 := by
          intro h0
          exact hprod (prod_eq_zero hi (by simp [h0]))
        omega
  omega

private theorem sum_erase_powerset {A : Type} [DecidableEq A] (s : Finset A)
    (f : Finset A → ℝ) :
    ∑ i ∈ s, ∑ u ∈ (s.erase i).powerset, f u =
      ∑ u ∈ s.powerset, ((s \ u).card : ℝ) * f u := by
  calc
    ∑ i ∈ s, ∑ u ∈ (s.erase i).powerset, f u
        = ∑ i ∈ s, ∑ u ∈ s.powerset, if i ∉ u then f u else 0 := by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext u
          simp only [mem_powerset, mem_filter, subset_erase]
    _ = ∑ u ∈ s.powerset, ∑ i ∈ s, if i ∉ u then f u else 0 := sum_comm
    _ = ∑ u ∈ s.powerset, ((s \ u).card : ℝ) * f u := by
          refine sum_congr rfl fun u _ => ?_
          have hfilt : s.filter (fun i => i ∉ u) = s \ u := by
            ext i
            simp [mem_sdiff]
          rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul]

private theorem sum_powerset_insert {A : Type} [DecidableEq A] {a : Finset A} {i : A}
    (hi : i ∉ a) (f : Finset A → ℝ) :
    ∑ u ∈ (insert i a).powerset, f u =
      (∑ u ∈ a.powerset, f u) + ∑ u ∈ a.powerset, f (insert i u) := by
  rw [powerset_insert, sum_union]
  · congr 1
    refine sum_image fun u hu v hv huv => ?_
    have hiu : i ∉ u := fun h => hi (mem_powerset.mp hu h)
    have hiv : i ∉ v := fun h => hi (mem_powerset.mp hv h)
    have herase := congrArg (fun t => t.erase i) huv
    simpa [erase_insert hiu, erase_insert hiv] using herase
  · refine disjoint_left.mpr fun u hu hmem => ?_
    rcases mem_image.mp hmem with ⟨v, _, rfl⟩
    exact hi (mem_powerset.mp hu (mem_insert_self i v))

private theorem mass_merge {A : Type} [DecidableEq A] (a : Finset A) (q : A → ℕ)
    (i j : A) (hj : j ∈ a) :
    mass a (merge q i j) =
      mass a q +
        ((q i : ℝ) + 1) *
          ∑ u ∈ (a.erase j).powerset, coeff a.card (u.card + 1) * ∏ k ∈ u, (q k : ℝ) := by
  unfold mass
  have hpow : a.powerset = (insert j (a.erase j)).powerset := by rw [insert_erase hj]
  rw [hpow, sum_powerset_insert (not_mem_erase j a), sum_powerset_insert (not_mem_erase j a)]
  have h1 :
      ∑ u ∈ (a.erase j).powerset, coeff a.card u.card * ∏ k ∈ u, (merge q i j k : ℝ) =
        ∑ u ∈ (a.erase j).powerset, coeff a.card u.card * ∏ k ∈ u, (q k : ℝ) := by
    refine sum_congr rfl fun u hu => ?_
    congr 1
    refine prod_congr rfl fun k hk => ?_
    have hkj : k ≠ j := fun h => not_mem_erase j a (mem_powerset.mp hu (h ▸ hk))
    simp [merge, Function.update_of_ne hkj]
  have h2 :
      ∑ u ∈ (a.erase j).powerset,
          coeff a.card (insert j u).card * ∏ k ∈ insert j u, (merge q i j k : ℝ) =
        (∑ u ∈ (a.erase j).powerset,
          coeff a.card (insert j u).card * ∏ k ∈ insert j u, (q k : ℝ)) +
          ((q i : ℝ) + 1) *
            ∑ u ∈ (a.erase j).powerset, coeff a.card (u.card + 1) * ∏ k ∈ u, (q k : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hju : j ∉ u := fun h => not_mem_erase j a (mem_powerset.mp hu h)
    have hprod : ∏ k ∈ u, (merge q i j k : ℝ) = ∏ k ∈ u, (q k : ℝ) := by
      refine prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := fun h => hju (h ▸ hk)
      simp [merge, Function.update_of_ne hkj]
    rw [card_insert_of_not_mem hju, prod_insert hju, prod_insert hju, hprod]
    simp only [merge, Function.update_self, Nat.cast_add, Nat.cast_one]
    ring
  rw [h1, h2, add_assoc]

/-- The terminal row identity for `mass` when the total length is less than `s.card`. -/
theorem terminal_row {A : Type} [DecidableEq A] (s : Finset A) (q : A → ℕ)
    (hq : ∑ i ∈ s, q i < s.card) :
    2 * (∑ i ∈ s, mass (s.erase i) q) = mass s q := by
  have hs_pos : 0 < s.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs_pos)
  have hstep :
      ∑ i ∈ s, mass (s.erase i) q =
        ∑ u ∈ s.powerset, ((s \ u).card : ℝ) * (coeff n u.card * ∏ k ∈ u, (q k : ℝ)) := by
    calc
      ∑ i ∈ s, mass (s.erase i) q
          = ∑ i ∈ s, ∑ u ∈ (s.erase i).powerset, coeff n u.card * ∏ k ∈ u, (q k : ℝ) := by
            refine sum_congr rfl fun i hi => ?_
            unfold mass
            have hcard : (s.erase i).card = n := by
              have := card_erase_of_mem hi
              omega
            rw [hcard]
      _ = ∑ u ∈ s.powerset, ((s \ u).card : ℝ) * (coeff n u.card * ∏ k ∈ u, (q k : ℝ)) :=
            sum_erase_powerset s _
  rw [hstep, mul_sum]
  unfold mass
  refine sum_congr rfl fun u hu => ?_
  have hus : u ⊆ s := mem_powerset.mp hu
  by_cases heq : u = s
  · subst heq
    have hprod : ∏ k ∈ u, (q k : ℝ) = 0 := prod_eq_zero_of_sum_lt_card u q hq
    simp [hprod]
  · have hlt : u.card < s.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hus, heq⟩)
    have hle : u.card ≤ n := by omega
    have hsdiff : (s \ u).card = n + 1 - u.card := by
      rw [card_sdiff hus, hn]
    rw [hn, coeff_succ_left hle, ← hsdiff]
    ring

/-- The chain row identity for `mass` at `i ∈ s` when `(∑ j ∈ s, q j) + 1 < s.card`. -/
theorem chain_row {A : Type} [DecidableEq A] (s : Finset A) (q : A → ℕ)
    (i : A) (hi : i ∈ s) (hq : (∑ j ∈ s, q j) + 1 < s.card) :
    3 * mass (s.erase i) q + 2 * (∑ j ∈ s.erase i, mass (s.erase i) (merge q i j)) = mass s q := by
  set a := s.erase i
  set n := a.card
  have ha_ins : insert i a = s := insert_erase hi
  have hi_a : i ∉ a := not_mem_erase i s
  have hs_card : s.card = n + 1 := by
    rw [← ha_ins, card_insert_of_not_mem hi_a]
  have hqa : ∑ j ∈ a, q j < n := by
    have hsum : ∑ j ∈ s, q j = q i + ∑ j ∈ a, q j := by
      rw [← ha_ins, sum_insert hi_a]
    omega
  have hmerge_sum :
      ∑ j ∈ a, mass a (merge q i j) =
        (n : ℝ) * mass a q +
          ((q i : ℝ) + 1) *
            ∑ u ∈ a.powerset,
              ((a \ u).card : ℝ) * (coeff n (u.card + 1) * ∏ k ∈ u, (q k : ℝ)) := by
    calc
      ∑ j ∈ a, mass a (merge q i j)
          = ∑ j ∈ a,
              (mass a q +
                ((q i : ℝ) + 1) *
                  ∑ u ∈ (a.erase j).powerset, coeff n (u.card + 1) * ∏ k ∈ u, (q k : ℝ)) :=
            sum_congr rfl fun j hj => mass_merge a q i j hj
      _ = (∑ _j ∈ a, mass a q) +
            ((q i : ℝ) + 1) *
              ∑ j ∈ a, ∑ u ∈ (a.erase j).powerset,
                coeff n (u.card + 1) * ∏ k ∈ u, (q k : ℝ) := by
            rw [sum_add_distrib, ← mul_sum]
      _ = (n : ℝ) * mass a q +
            ((q i : ℝ) + 1) *
              ∑ u ∈ a.powerset,
                ((a \ u).card : ℝ) * (coeff n (u.card + 1) * ∏ k ∈ u, (q k : ℝ)) := by
            rw [sum_const, nsmul_eq_mul, sum_erase_powerset]
  have hrhs :
      mass s q =
        ∑ u ∈ a.powerset,
          (coeff (n + 1) u.card + (q i : ℝ) * coeff (n + 1) (u.card + 1)) *
            ∏ k ∈ u, (q k : ℝ) := by
    unfold mass
    have hpow : s.powerset = (insert i a).powerset := by rw [ha_ins]
    rw [hpow, sum_powerset_insert hi_a, hs_card, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hiu : i ∉ u := fun h => hi_a (mem_powerset.mp hu h)
    rw [card_insert_of_not_mem hiu, prod_insert hiu]
    ring
  rw [hmerge_sum, hrhs]
  have hlhs :
      3 * mass a q +
          2 *
            ((n : ℝ) * mass a q +
              ((q i : ℝ) + 1) *
                ∑ u ∈ a.powerset,
                  ((a \ u).card : ℝ) * (coeff n (u.card + 1) * ∏ k ∈ u, (q k : ℝ))) =
        ∑ u ∈ a.powerset,
          ((3 + 2 * (n : ℝ)) * coeff n u.card +
              2 * ((q i : ℝ) + 1) * (((a \ u).card : ℝ) * coeff n (u.card + 1))) *
            ∏ k ∈ u, (q k : ℝ) := by
    have hlin :
        3 * mass a q +
            2 *
              ((n : ℝ) * mass a q +
                ((q i : ℝ) + 1) *
                  ∑ u ∈ a.powerset,
                    ((a \ u).card : ℝ) * (coeff n (u.card + 1) * ∏ k ∈ u, (q k : ℝ))) =
          (3 + 2 * (n : ℝ)) * mass a q +
            2 * ((q i : ℝ) + 1) *
              ∑ u ∈ a.powerset,
                ((a \ u).card : ℝ) * (coeff n (u.card + 1) * ∏ k ∈ u, (q k : ℝ)) := by ring
    rw [hlin]
    unfold mass
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    ring
  rw [hlhs]
  refine sum_congr rfl fun u hu => ?_
  have hua : u ⊆ a := mem_powerset.mp hu
  by_cases heq : u = a
  · subst heq
    have hprod : ∏ k ∈ a, (q k : ℝ) = 0 := prod_eq_zero_of_sum_lt_card a q hqa
    simp [hprod]
  · have hlt : u.card < n := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hua, heq⟩)
    have hle : u.card ≤ n := Nat.le_of_lt hlt
    have hle1 : u.card + 1 ≤ n := hlt
    have hcoeff_eq :
        (3 + 2 * (n : ℝ)) * coeff n u.card +
            2 * ((q i : ℝ) + 1) * (((a \ u).card : ℝ) * coeff n (u.card + 1)) =
          coeff (n + 1) u.card + (q i : ℝ) * coeff (n + 1) (u.card + 1) := by
      have hc1 : coeff (n + 1) u.card = 2 * ((n : ℝ) + 1 - (u.card : ℝ)) * coeff n u.card := by
        rw [coeff_succ_left hle, Nat.cast_sub (by omega : u.card ≤ n + 1),
          Nat.cast_add, Nat.cast_one]
      have hc2 : 2 * ((a \ u).card : ℝ) * coeff n (u.card + 1) = coeff (n + 1) (u.card + 1) := by
        rw [coeff_succ_left hle1, Nat.succ_sub_succ, ← card_sdiff hua]
      have hc3 : coeff (n + 1) (u.card + 1) = -(2 * (u.card : ℝ) + 1) * coeff n u.card :=
        coeff_succ_succ n u.card
      calc
        (3 + 2 * (n : ℝ)) * coeff n u.card +
            2 * ((q i : ℝ) + 1) * (((a \ u).card : ℝ) * coeff n (u.card + 1))
            = (3 + 2 * (n : ℝ)) * coeff n u.card +
                ((q i : ℝ) + 1) * (2 * ((a \ u).card : ℝ) * coeff n (u.card + 1)) := by ring
        _ = (3 + 2 * (n : ℝ)) * coeff n u.card +
              ((q i : ℝ) + 1) * coeff (n + 1) (u.card + 1) := by rw [hc2]
        _ = (3 + 2 * (n : ℝ)) * coeff n u.card +
              coeff (n + 1) (u.card + 1) + (q i : ℝ) * coeff (n + 1) (u.card + 1) := by ring
        _ = (3 + 2 * (n : ℝ)) * coeff n u.card +
              (-(2 * (u.card : ℝ) + 1) * coeff n u.card) +
              (q i : ℝ) * coeff (n + 1) (u.card + 1) := by rw [hc3]
        _ = 2 * ((n : ℝ) + 1 - (u.card : ℝ)) * coeff n u.card +
              (q i : ℝ) * coeff (n + 1) (u.card + 1) := by ring
        _ = coeff (n + 1) u.card + (q i : ℝ) * coeff (n + 1) (u.card + 1) := by rw [← hc1]
    rw [hcoeff_eq]

#print axioms terminal_row
#print axioms chain_row

end ChainMass
