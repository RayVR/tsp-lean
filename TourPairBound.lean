import TourPermutation

/-!
# Pair distance bound from one tour

A tour puts all cities in cyclic order by `Fin n`.
At shift `t` the distance sum is at most `min t (n - t)` times the tour cost.

The sum of these coefficients is at most `n^2/4`.
-/

namespace FundamentalMatch

open Finset TSPRealTours

private theorem sum_min_bound (n : ℕ) :
    4 * ∑ t ∈ range n, min t (n - t) ≤ n ^ 2 := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have ih := sum_min_bound n
    have hstep : ∑ t ∈ range (n + 2), min t (n + 2 - t) =
        (∑ u ∈ range n, min u (n - u)) + n + 1 := by
      rw [sum_range_succ', sum_range_succ]
      simp only [Nat.min_eq_left (Nat.zero_le _), add_zero]
      have hmid : ∑ u ∈ range n, min (u + 1) (n + 2 - (u + 1)) =
          ∑ u ∈ range n, (min u (n - u) + 1) := by
        refine sum_congr rfl fun u hu => ?_
        have hlt : u < n := mem_range.mp hu
        omega
      rw [hmid, sum_add_distrib, sum_const, card_range]
      have hlast : min (n + 1) (n + 2 - (n + 1)) = 1 := by omega
      rw [hlast]
      simp [add_assoc]
    rw [hstep]
    nlinarith

private theorem shift_le_mul_cycle {n : ℕ} [NeZero n] (d : Fin n → Fin n → ℝ)
    (dz : ∀ i, d i i = 0) (dt : ∀ i j k, d i k ≤ d i j + d j k) (t : ℕ) :
    (∑ i : Fin n, d i (i + (t : Fin n))) ≤ (t : ℝ) * ∑ i : Fin n, d i (i + 1) := by
  have hpoint (i : Fin n) :
      d i (i + (t : Fin n)) ≤ ∑ m ∈ range t, d (i + (m : Fin n)) (i + (m : Fin n) + 1) := by
    induction t with
    | zero => simp [dz]
    | succ m ih =>
      rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
      exact (dt i (i + (m : Fin n)) (i + (m : Fin n) + 1)).trans (add_le_add_right ih _)
  calc
    (∑ i : Fin n, d i (i + (t : Fin n)))
        ≤ ∑ i : Fin n, ∑ m ∈ range t, d (i + (m : Fin n)) (i + (m : Fin n) + 1) :=
          sum_le_sum fun i _ => hpoint i
    _ = ∑ m ∈ range t, ∑ i : Fin n, d (i + (m : Fin n)) (i + (m : Fin n) + 1) := sum_comm
    _ = ∑ _m ∈ range t, ∑ i : Fin n, d i (i + 1) := by
          refine sum_congr rfl fun m _ => ?_
          exact Equiv.sum_comp (Equiv.addRight (m : Fin n)) (fun j => d j (j + 1))
    _ = (t : ℝ) * ∑ i : Fin n, d i (i + 1) := by simp

/-- For each tour on a finite metric space, `4 * (∑ i, ∑ j, c i j)` is equal to or less
than `(Fintype.card V : ℝ)^2 * pathCost c r l r`. -/
theorem pair_sum_tour {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k) (r : V) (l : List V)
    (hl : IsTour r l) :
    4 * (∑ i, ∑ j, c i j) ≤ (Fintype.card V : ℝ)^2 * pathCost c r l r := by
  haveI : Nonempty V := ⟨r⟩
  let n := Fintype.card V
  haveI : NeZero n := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  let L := r :: l
  have hnd : L.Nodup := List.nodup_cons.mpr ⟨hl.2.1, hl.1⟩
  have hmem : ∀ v : V, v ∈ L := fun v => List.mem_cons.mpr (hl.2.2 v)
  have hlen : L.length = n := by
    have hfin : L.toFinset = univ := by
      ext v
      simpa using hmem v
    rw [← List.toFinset_card_of_nodup hnd, hfin, card_univ]
  let f : Fin n → V := fun i => L[i.val]'(hlen.symm ▸ i.isLt)
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact (hnd.getElem_inj_iff).mp hij
  have hf_surj : Function.Surjective f := by
    intro v
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hmem v)
    exact ⟨⟨k, hlen ▸ hk⟩, rfl⟩
  let e : Fin n ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let d : Fin n → Fin n → ℝ := fun i j => c (e i) (e j)
  have ds : ∀ i j, d i j = d j i := fun i j => cs (e i) (e j)
  have dz : ∀ i, d i i = 0 := fun i => cz (e i)
  have dt : ∀ i j k, d i k ≤ d i j + d j k := fun i j k => ct (e i) (e j) (e k)
  have dn : ∀ i j, 0 ≤ d i j := fun i j => by linarith [dt i j i, dz i, ds i j]
  have hreidx : (∑ i : V, ∑ j : V, c i j) = ∑ i : Fin n, ∑ j : Fin n, d i j := by
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    exact (Equiv.sum_comp e (c (e i))).symm
  have harcs : SelectedCutTours.arcs r l r =
      (List.finRange n).map fun i => (e i, e (i + 1)) := by
    apply List.ext_getElem
    · simp only [SelectedCutTours.arcs, List.length_zip, List.length_cons,
        List.length_append, List.length_singleton, min_self, List.length_map,
        List.length_finRange]
      simpa [L] using hlen
    · intro k hk₁ hk₂
      have hkn : k < n := by simpa using hk₂
      simp only [SelectedCutTours.arcs, List.getElem_zip, List.getElem_map,
        List.getElem_finRange]
      apply Prod.ext
      · rfl
      · change (l ++ [r])[k]'_ = L[((⟨k, hkn⟩ : Fin n) + 1).val]'_
        have hval_mod : ((⟨k, hkn⟩ : Fin n) + 1).val = (k + 1) % n := by
          rw [Fin.val_add]
          change (k + (1 : Fin n).val) % n = (k + 1) % n
          rw [Fin.val_one']
          exact Nat.add_mod_mod k 1 n
        by_cases hlt : k + 1 < n
        · have hl_len : k < l.length := by
            have : l.length + 1 = n := by simpa [L] using hlen
            omega
          rw [List.getElem_append_left hl_len]
          have hval : ((⟨k, hkn⟩ : Fin n) + 1).val = k + 1 :=
            hval_mod.trans (Nat.mod_eq_of_lt hlt)
          simp [L, hval]
        · have hkeq : k = l.length := by
            have : l.length + 1 = n := by simpa [L] using hlen
            omega
          rw [List.getElem_append_right (le_of_eq hkeq.symm)]
          have hk1 : k + 1 = n := by omega
          have hval : ((⟨k, hkn⟩ : Fin n) + 1).val = 0 := by
            rw [hval_mod, hk1, Nat.mod_self]
          simp only [hval]
          simp [L, hkeq]
  have hcost : pathCost c r l r = ∑ i : Fin n, d i (i + 1) := by
    rw [← TourDecomposition.sum_arcs_eq_pathCost c r l hl, harcs]
    have hfin : ((List.finRange n).map fun i => (e i, e (i + 1))).toFinset =
        univ.image fun i : Fin n => (e i, e (i + 1)) := by
      ext p
      simp [List.mem_finRange]
    rw [hfin, sum_image]
    intro i _ j _ hij
    exact e.injective (Prod.mk.inj hij).1
  have hP_nonneg : 0 ≤ pathCost c r l r := by
    rw [hcost]
    exact sum_nonneg fun i _ => dn i (i + 1)
  have hshift (t : Fin n) :
      (∑ i : Fin n, d i (i + t)) ≤ ((min t.val (n - t.val) : ℕ) : ℝ) * pathCost c r l r := by
    have hfwd : (∑ i : Fin n, d i (i + t)) ≤ (t.val : ℝ) * pathCost c r l r := by
      rw [hcost]
      simpa using shift_le_mul_cycle d dz dt t.val
    have hbwd : (∑ i : Fin n, d i (i + t)) ≤ ((n - t.val : ℕ) : ℝ) * pathCost c r l r := by
      have hneg : ((n - t.val : ℕ) : Fin n) = -t := by
        apply eq_neg_of_add_eq_zero_left
        rw [show ((n - t.val : ℕ) : Fin n) + t =
            ((n - t.val : ℕ) : Fin n) + ((t.val : ℕ) : Fin n) by simp,
          ← Nat.cast_add, Nat.sub_add_cancel t.isLt.le, Fin.natCast_self]
      have hsym : (∑ i : Fin n, d i (i + t)) = ∑ i : Fin n, d i (i + (-t)) := by
        rw [← Equiv.sum_comp (Equiv.addRight (-t)) (fun i => d i (i + t))]
        refine sum_congr rfl fun i _ => ?_
        change d (i + -t) (i + -t + t) = d i (i + -t)
        rw [neg_add_cancel_right]
        exact ds (i + -t) i
      rw [hsym, ← hneg, hcost]
      exact shift_le_mul_cycle d dz dt (n - t.val)
    rcases le_total t.val (n - t.val) with h | h
    · simpa [Nat.min_eq_left h] using hfwd
    · simpa [Nat.min_eq_right h] using hbwd
  have hpair_le :
      (∑ i : Fin n, ∑ j : Fin n, d i j) ≤
        (∑ t : Fin n, ((min t.val (n - t.val) : ℕ) : ℝ)) * pathCost c r l r := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, d i j)
          = ∑ i : Fin n, ∑ t : Fin n, d i (i + t) :=
            sum_congr rfl fun i _ => (Equiv.sum_comp (Equiv.addLeft i) (d i)).symm
      _ = ∑ t : Fin n, ∑ i : Fin n, d i (i + t) := sum_comm
      _ ≤ ∑ t : Fin n, ((min t.val (n - t.val) : ℕ) : ℝ) * pathCost c r l r :=
            sum_le_sum fun t _ => hshift t
      _ = (∑ t : Fin n, ((min t.val (n - t.val) : ℕ) : ℝ)) * pathCost c r l r :=
            (sum_mul _ _ _).symm
  have hmin_sum :
      (4 : ℝ) * (∑ t : Fin n, ((min t.val (n - t.val) : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2 := by
    have hnat : 4 * ∑ t : Fin n, min t.val (n - t.val) ≤ n ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun t => min t (n - t))]
      exact sum_min_bound n
    exact_mod_cast hnat
  calc
    4 * (∑ i, ∑ j, c i j)
        = 4 * (∑ i : Fin n, ∑ j : Fin n, d i j) := by rw [hreidx]
    _ ≤ 4 * ((∑ t : Fin n, ((min t.val (n - t.val) : ℕ) : ℝ)) * pathCost c r l r) := by
          linarith [hpair_le]
    _ = (4 * ∑ t : Fin n, ((min t.val (n - t.val) : ℕ) : ℝ)) * pathCost c r l r := by ring
    _ ≤ (n : ℝ) ^ 2 * pathCost c r l r :=
          mul_le_mul_of_nonneg_right hmin_sum hP_nonneg

#print axioms pair_sum_tour

end FundamentalMatch
