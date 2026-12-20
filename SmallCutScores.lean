import PercolationRates

/-!
# Small cuts in a graph with no smaller violation

Scale the component costs by 8192. Each vertex has two possible sides of the cut.
The outer recursion tests all partitions of the number of edges to the exterior.
-/

namespace RailBridge.Uniform
open Finset

def crossFloor (k d j a : ℕ) : ℕ :=
  max (width j - a) (width (k-j) - (d-a))

def saved (d a : ℕ) : ℕ := if a = 0 ∨ a = d then 1 else 0

def points (k d j a : ℕ) : ℕ :=
  if j = 0 ∨ k < 2*j then 0 else
    (if k = 2*j then 1 else 2) * (if j = 2 then 3 else 4) *
      2 ^ (10 + saved d a - crossFloor k d j a)

def subtotal (k d : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], j, a => points k d j a
  | h :: t, j, a => subtotal k d t j a + subtotal k d t (j+1) (a+h)

private def checkCuts (k d : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, n, _, l => decide (n = 0 → 6 * subtotal k d l 0 0 ≤ 8192 * (k-1))
  | r+1, n, b, l =>
      decide (r*b + b < n) || (List.range (min b n + 1)).all fun h =>
        checkCuts k d r (n-h) h (h::l)

set_option maxHeartbeats 2000000 in
private theorem checked_cuts :
    (List.range 9).all (fun k => [6,8].all fun d =>
      !(decide (3 ≤ k ∧ d < width k)) || checkCuts k d k d d []) = true := by
  decide +kernel

private theorem checkCuts_sound {V : Type} [DecidableEq V] {k d r b : ℕ} {l : List ℕ}
    (U : Finset V) (f : V → ℕ) (hc : U.card = r) (hb : ∀ v ∈ U, f v ≤ b)
    (ht : checkCuts k d r (∑ v ∈ U, f v) b l = true) :
    6 * ∑ A ∈ U.powerset, subtotal k d l A.card (∑ v ∈ A, f v) ≤ 8192 * (k-1) := by
  induction r generalizing U b l with
  | zero =>
    have hu := card_eq_zero.mp hc
    subst U
    simpa [checkCuts] using ht
  | succ r ih =>
    obtain ⟨v, hv, hm⟩ := exists_max_image U f (card_pos.mp (by omega))
    have hle : ∑ v ∈ U, f v ≤ r * b + b := by
      refine le_trans (sum_le_card_nsmul U f b hb) ?_
      simp only [hc, smul_eq_mul, Nat.succ_mul, le_refl]
    have hin : f v ∈ List.range (min b (∑ w ∈ U, f w) + 1) := by
      exact List.mem_range.mpr (Nat.lt_succ_of_le
        (le_min (hb v hv) (single_le_sum (fun _ _ => Nat.zero_le _) hv)))
    simp only [checkCuts, decide_eq_true_eq, Bool.or_eq_true] at ht
    have ht' := List.all_eq_true.mp (ht.resolve_left (not_lt.mpr hle)) (f v) hin
    rw [← sum_erase_add U f hv, Nat.add_sub_cancel] at ht'
    have he := ih (b := f v) (l := f v :: l) (U.erase v)
      (by rw [card_erase_of_mem hv]; omega) (fun w hw => hm w (mem_of_mem_erase hw)) ht'
    have hsub : ∑ A ∈ U.powerset, subtotal k d l A.card (∑ w ∈ A, f w) =
        ∑ A ∈ (U.erase v).powerset, subtotal k d (f v :: l) A.card (∑ w ∈ A, f w) := by
      conv_lhs => rw [← insert_erase hv, sum_powerset_insert (not_mem_erase v U)]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun A hA => ?_
      have hn : v ∉ A := fun h => not_mem_erase v U (mem_powerset.mp hA h)
      rw [card_insert_of_not_mem hn, sum_insert hn, subtotal, Nat.add_comm (f v)]
    rwa [hsub]

theorem points_bound {V : Type} [DecidableEq V] {k d : ℕ} (U : Finset V) (f : V → ℕ)
    (hc : U.card = k) (hk : 3 ≤ k) (hk' : k ≤ 8)
    (hd : d = 6 ∨ d = 8) (h : d < width k) (hf : ∑ v ∈ U, f v = d) :
    6 * (∑ A ∈ U.powerset, points k d A.card (∑ v ∈ A, f v)) ≤ 8192 * (k - 1) := by
  have hb : ∀ v ∈ U, f v ≤ d := fun _ hv =>
    (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hv).trans hf.le
  have ht := List.all_eq_true.mp
    (List.all_eq_true.mp checked_cuts k (List.mem_range.mpr (by omega))) d (by simpa using hd)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
  apply checkCuts_sound (l := []) U f hc hb
  rw [hf]
  exact ht.resolve_left (not_not.mpr ⟨hk,h⟩)

#print axioms points_bound

end RailBridge.Uniform

/-!
# Local excess bound

A partition has at most one part with more than half of the vertices.
Two parts of half the size give a total of one unit.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

def smallCost (k j : ℕ) : ℝ := if 2*j < k then 1 else if 2*j = k then 1/2 else 0

omit [Fintype V] in
private lemma card_parts_sub_one_le (P : Finpartition U) :
    (P.parts.card : ℝ) - 1 ≤ ∑ A ∈ P.parts, smallCost U.card A.card := by
  have hsum : ∑ A ∈ P.parts, A.card = U.card := P.sum_card_parts
  suffices h : ∑ A ∈ P.parts, (1 - smallCost U.card A.card) ≤ 1 by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h
    linarith
  by_cases hbig : ∃ A ∈ P.parts, U.card < 2 * A.card
  · rcases hbig with ⟨A, hA, hAlarge⟩
    have hzero : ∀ B ∈ P.parts, B ≠ A → 1 - smallCost U.card B.card = 0 := by
      intro B hB hBA
      have hpair : A.card + B.card ≤ U.card := by
        have hsub : ({A, B} : Finset (Finset V)) ⊆ P.parts := by
          intro C hC
          simp only [mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := Finset.card) hsub
        rw [sum_pair hBA.symm, hsum] at hle
        exact hle
      have hlt : 2 * B.card < U.card := by omega
      simp [smallCost, hlt]
    rw [Finset.sum_eq_single_of_mem A hA hzero]
    have h1 : ¬ (2 * A.card < U.card) := by omega
    have h2 : 2 * A.card ≠ U.card := by omega
    simp [smallCost, h1, h2]
  · push_neg at hbig
    rcases Nat.eq_zero_or_pos U.card with hU | hU
    · have hempty : P.parts = ∅ := by
        by_contra hne
        obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hpos : 0 < A.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hA))
        have hle : A.card ≤ U.card := card_le_card (P.le hA)
        omega
      simp [hempty]
    · have hterm : ∀ A ∈ P.parts, (1 - smallCost U.card A.card) * (U.card : ℝ) ≤ (A.card : ℝ) := by
        intro A hA
        have hle := hbig A hA
        simp only [smallCost]
        split_ifs with h1 h2
        · simp
        · have h2r : (2 : ℝ) * (A.card : ℝ) = (U.card : ℝ) := by exact_mod_cast h2
          linarith
        · omega
      have hmul : (∑ A ∈ P.parts, (1 - smallCost U.card A.card)) * (U.card : ℝ) ≤ (U.card : ℝ) := by
        calc
          (∑ A ∈ P.parts, (1 - smallCost U.card A.card)) * (U.card : ℝ)
              = ∑ A ∈ P.parts, (1 - smallCost U.card A.card) * (U.card : ℝ) := sum_mul _ _ _
          _ ≤ ∑ A ∈ P.parts, (A.card : ℝ) := sum_le_sum hterm
          _ = (U.card : ℝ) := by exact_mod_cast hsum
      have hUr : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU
      nlinarith

theorem excess_local (hw : VoidLaw g w) (U : Finset V) :
    excess g w U ≤ ∑ A ∈ U.powerset, smallCost U.card A.card *
      mass w (fun X => A ∈ (clusters g X U).parts) := by
  calc
    excess g w U
        = ∑ X, w X * (((clusters g X U).parts.card : ℝ) - 1) := rfl
    _ ≤ ∑ X, w X * ∑ A ∈ (clusters g X U).parts, smallCost U.card A.card := by
          refine sum_le_sum fun X _ => ?_
          exact mul_le_mul_of_nonneg_left (card_parts_sub_one_le (clusters g X U)) (hw.1 X)
    _ = ∑ X, ∑ A ∈ U.powerset,
          smallCost U.card A.card * (if A ∈ (clusters g X U).parts then w X else 0) := by
          refine sum_congr rfl fun X _ => ?_
          rw [mul_sum]
          have hsub : (clusters g X U).parts ⊆ U.powerset := fun A hA =>
            mem_powerset.mpr ((clusters g X U).le hA)
          calc
            ∑ A ∈ (clusters g X U).parts, w X * smallCost U.card A.card
                = ∑ A ∈ (clusters g X U).parts,
                    smallCost U.card A.card * (if A ∈ (clusters g X U).parts then w X else 0) :=
                  sum_congr rfl fun A hA => by simp [hA, mul_comm]
            _ = ∑ A ∈ U.powerset,
                    smallCost U.card A.card * (if A ∈ (clusters g X U).parts then w X else 0) :=
                  sum_subset hsub fun A _ hA => by simp [hA]
    _ = ∑ A ∈ U.powerset, ∑ X,
          smallCost U.card A.card * (if A ∈ (clusters g X U).parts then w X else 0) :=
          sum_comm
    _ = ∑ A ∈ U.powerset, smallCost U.card A.card *
          mass w (fun X => A ∈ (clusters g X U).parts) := by
          refine sum_congr rfl fun A _ => ?_
          rw [← mul_sum, mass]
          congr 1
          refine sum_congr rfl fun X _ => ?_
          split_ifs <;> rfl

end
end RailBridge.Uniform

/-!
# Score cast

The integer scores bound the contribution to the mean after division by 8192.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

theorem score_cast {k d j a c l : ℕ} {p : ℝ}
    (hj : 1 ≤ j) (hk : 2 * j ≤ k)
    (hl : c + crossFloor k d j a ≤ l + 1 + saved d a)
    (hp : p ≤ (if j = 2 then (3:ℝ)/4 else 1) * (2 ^ c / 2 ^ (l+1))) :
    smallCost k j * p ≤ (points k d j a : ℝ) / 8192 := by
  have hpow : (2 : ℝ) ^ c / (2 : ℝ) ^ (l + 1) ≤
      (2 : ℝ) ^ (10 + saved d a - crossFloor k d j a) / 1024 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hle : (2 : ℝ) ^ (c + 10) ≤
        (2 : ℝ) ^ (l + 1 + (10 + saved d a - crossFloor k d j a)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add, pow_add] at hle
    have h1024 : (2 : ℝ) ^ 10 = 1024 := by norm_num
    rw [h1024] at hle
    linarith
  have hsmall : 0 ≤ smallCost k j := by
    unfold smallCost
    split_ifs <;> norm_num
  have hfac : 0 ≤ (if j = 2 then (3 : ℝ) / 4 else 1) := by
    split_ifs <;> norm_num
  have h1 : smallCost k j * p ≤
      smallCost k j * ((if j = 2 then (3 : ℝ) / 4 else 1) *
        ((2 : ℝ) ^ (10 + saved d a - crossFloor k d j a) / 1024)) :=
    mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hpow hfac)) hsmall
  refine h1.trans_eq ?_
  unfold smallCost points
  rw [if_neg (by omega : ¬ (j = 0 ∨ k < 2 * j))]
  split_ifs <;> first | omega | (push_cast; linarith)

#print axioms score_cast

end
end RailBridge.Uniform
