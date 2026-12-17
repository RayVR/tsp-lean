import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
Local probability bounds for triple moment tables on finite sets.
-/

namespace TripleMoments

section Definitions

variable {E : Type*} [DecidableEq E]

/-- Marginal sum identity for a group `R` on subsets of size `2` or less. -/
def GroupEq (m : Finset E → ℝ) (R : Finset E) : Prop :=
  ∀ S : Finset E, S.card ≤ 2 → ∑ e ∈ R, m (insert e S) = m S

/-- Expected sum on pairs from groups `P` and `Q`. -/
noncomputable def pair (m : Finset E → ℝ) (P Q : Finset E) (f : E → E → ℝ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ Q, m {p, q} * f p q

/-- Half of the sum on different pairs in `R`. -/
noncomputable def off (m : Finset E → ℝ) (R : Finset E) (f : E → E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * f p q

end Definitions

section Helpers

variable {E : Type*} [DecidableEq E]

private theorem card_pair_le_two (a b : E) : ({a, b} : Finset E).card ≤ 2 := by
  exact le_trans (Finset.card_insert_le a {b}) (by simp)

private theorem card_triple_le_three (a b c : E) : ({a, b, c} : Finset E).card ≤ 3 := by
  exact le_trans (Finset.card_insert_le a {b, c}) (Nat.add_le_add_right (card_pair_le_two b c) 1)

private theorem triple_eq_insert_mid (x y z : E) :
    ({x, y, z} : Finset E) = insert y {x, z} :=
  Finset.insert_comm x y {z}

private theorem triple_eq_insert_right (x y z : E) :
    ({x, y, z} : Finset E) = insert z {x, y} := by
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem sum_erase_comm (R : Finset E) (g : E → E → ℝ) :
    ∑ p ∈ R, ∑ q ∈ R.erase p, g p q = ∑ q ∈ R, ∑ p ∈ R.erase q, g p q := by
  have h1 : ∀ p ∈ R, ∑ q ∈ R.erase p, g p q = ∑ q ∈ R, if q = p then 0 else g p q := by
    intro p hp
    have hs := Finset.add_sum_erase R (fun q => if q = p then 0 else g p q) hp
    simp only [↓reduceIte, zero_add] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp [(Finset.mem_erase.mp hq).1]
  have h2 : ∀ q ∈ R, ∑ p ∈ R.erase q, g p q = ∑ p ∈ R, if p = q then 0 else g p q := by
    intro q hq
    have hs := Finset.add_sum_erase R (fun p => if p = q then 0 else g p q) hq
    simp only [↓reduceIte, zero_add] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [(Finset.mem_erase.mp hp).1]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p = q
  · subst h
    simp
  · simp [h, Ne.symm h]

private theorem sum_erase_eq_singleton
    (m : Finset E → ℝ) (R : Finset E)
    (hdeg : ∀ p ∈ R, ∑ q ∈ R, m {p, q} = 2 * m {p})
    {p : E} (hp : p ∈ R) :
    ∑ q ∈ R.erase p, m {p, q} = m {p} := by
  have hsplit := Finset.add_sum_erase R (fun q => m {p, q}) hp
  dsimp only at hsplit
  rw [hdeg p hp, Finset.pair_eq_singleton, two_mul] at hsplit
  exact add_left_cancel hsplit

end Helpers

section Main

variable {E : Type*} [DecidableEq E]

/-- `pair` commutes when the groups and arguments swap. -/
theorem pair_comm (m : Finset E → ℝ) (P Q : Finset E) (f : E → E → ℝ) :
    pair m P Q f = pair m Q P (fun q p => f p q) := by
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.pair_comm]

/-- Local bound for `pair` from three group identities. -/
theorem pair_le_add_add_sum
    (m : Finset E → ℝ) (X Y Z : Finset E)
    (hX : GroupEq m X) (hY : GroupEq m Y) (hZ : GroupEq m Z)
    (hm : ∀ S : Finset E, S.card ≤ 3 → 0 ≤ m S)
    (f g h : E → E → ℝ) (c : E → ℝ)
    (hbound : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, f x y ≤ g x z + h y z + c z) :
    pair m X Y f ≤ pair m X Z g + pair m Y Z h + ∑ z ∈ Z, m {z} * c z := by
  have hpt :
      ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, m {x, y, z} * f x y ≤
        ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
          (m {x, y, z} * g x z + m {x, y, z} * h y z + m {x, y, z} * c z) := by
    refine Finset.sum_le_sum fun x hx => ?_
    refine Finset.sum_le_sum fun y hy => ?_
    refine Finset.sum_le_sum fun z hz => ?_
    have hmul :=
      mul_le_mul_of_nonneg_left (hbound x hx y hy z hz)
        (hm {x, y, z} (card_triple_le_three x y z))
    simpa [mul_add] using hmul
  have hlhs :
      ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, m {x, y, z} * f x y = pair m X Y f := by
    unfold pair
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ z ∈ Z, m {x, y, z} = m {x, y} := by
      have heq : ∑ z ∈ Z, m {x, y, z} = ∑ z ∈ Z, m (insert z {x, y}) :=
        Finset.sum_congr rfl fun z _ => by rw [triple_eq_insert_right]
      rw [heq]
      exact hZ {x, y} (card_pair_le_two x y)
    rw [hsum]
  have hrhs_split :
      ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
        (m {x, y, z} * g x z + m {x, y, z} * h y z + m {x, y, z} * c z) =
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, m {x, y, z} * g x z) +
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, m {x, y, z} * h y z) +
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, m {x, y, z} * c z) := by
    simp only [Finset.sum_add_distrib]
  have hterm1 :
      ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, m {x, y, z} * g x z = pair m X Z g := by
    unfold pair
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ y ∈ Y, m {x, y, z} = m {x, z} := by
      have heq : ∑ y ∈ Y, m {x, y, z} = ∑ y ∈ Y, m (insert y {x, z}) :=
        Finset.sum_congr rfl fun y _ => by rw [triple_eq_insert_mid]
      rw [heq]
      exact hY {x, z} (card_pair_le_two x z)
    rw [hsum]
  have hterm2 :
      ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, m {x, y, z} * h y z = pair m Y Z h := by
    unfold pair
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ x ∈ X, m {x, y, z} = m {y, z} :=
      hX {y, z} (card_pair_le_two y z)
    rw [hsum]
  have hterm3 :
      ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, m {x, y, z} * c z = ∑ z ∈ Z, m {z} * c z := by
    have hstep1 :
        ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, m {x, y, z} * c z =
          ∑ y ∈ Y, ∑ z ∈ Z, m {y, z} * c z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_mul]
      rw [hX {y, z} (card_pair_le_two y z)]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul]
    have hcard : ({z} : Finset E).card ≤ 2 := by simp
    rw [hY {z} hcard]
  rw [hlhs, hrhs_split, hterm1, hterm2, hterm3] at hpt
  exact hpt

/-- Distinct elements in a group have zero pair weight. -/
theorem pair_eq_zero_of_groupEq
    (m : Finset E → ℝ) (R : Finset E)
    (hR : GroupEq m R)
    (hm : ∀ S : Finset E, S.card ≤ 2 → 0 ≤ m S)
    {p q : E} (hp : p ∈ R) (hq : q ∈ R) (hne : p ≠ q) :
    m {p, q} = 0 := by
  have hcard1 : ({p} : Finset E).card ≤ 2 := by simp
  have hsum := hR {p} hcard1
  have hsplit := Finset.add_sum_erase R (fun e => m (insert e {p})) hp
  dsimp only at hsplit
  rw [hsum, Finset.insert_eq_of_mem (Finset.mem_singleton_self p)] at hsplit
  have hzero : ∑ e ∈ R.erase p, m (insert e {p}) = 0 := by
    have heq : m {p} + ∑ e ∈ R.erase p, m (insert e {p}) = m {p} + 0 := by
      rw [add_zero]
      exact hsplit
    exact add_left_cancel heq
  have hnn : ∀ e ∈ R.erase p, 0 ≤ m (insert e {p}) := fun e _ =>
    hm (insert e {p}) (card_pair_le_two e p)
  have hqmem : q ∈ R.erase p := Finset.mem_erase.mpr ⟨hne.symm, hq⟩
  have hqp : m (insert q {p}) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero q hqmem
  simpa [Finset.pair_comm] using hqp

/-- On a disjoint union of two groups, `off` equals `pair` for symmetric `f`. -/
theorem off_union_eq_pair
    (m : Finset E → ℝ) (P Q : Finset E)
    (hdisj : Disjoint P Q)
    (hP : GroupEq m P) (hQ : GroupEq m Q)
    (hm : ∀ S : Finset E, S.card ≤ 2 → 0 ≤ m S)
    (f : E → E → ℝ)
    (hsymm : ∀ p ∈ P ∪ Q, ∀ q ∈ P ∪ Q, f p q = f q p) :
    off m (P ∪ Q) f = pair m P Q f := by
  unfold off
  rw [Finset.sum_union hdisj]
  have hpartP :
      ∑ p ∈ P, ∑ q ∈ (P ∪ Q).erase p, m {p, q} * f p q = pair m P Q f := by
    unfold pair
    refine Finset.sum_congr rfl fun p hp => ?_
    have herase : (P ∪ Q).erase p = P.erase p ∪ Q := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, hqP | hqQ⟩
        · exact Or.inl ⟨hne, hqP⟩
        · exact Or.inr hqQ
      · rintro (⟨hne, hqP⟩ | hqQ)
        · exact ⟨hne, Or.inl hqP⟩
        · refine ⟨?_, Or.inr hqQ⟩
          intro heq
          subst heq
          exact Finset.disjoint_left.mp hdisj hp hqQ
    have hdisj' : Disjoint (P.erase p) Q :=
      hdisj.mono_left (Finset.erase_subset p P)
    rw [herase, Finset.sum_union hdisj']
    have hwithin : ∑ q ∈ P.erase p, m {p, q} * f p q = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq' := Finset.mem_erase.mp hq
      rw [pair_eq_zero_of_groupEq m P hP hm hp hq'.2 hq'.1.symm, zero_mul]
    rw [hwithin, zero_add]
  have hpartQ :
      ∑ p ∈ Q, ∑ q ∈ (P ∪ Q).erase p, m {p, q} * f p q = pair m Q P f := by
    unfold pair
    refine Finset.sum_congr rfl fun p hp => ?_
    have herase : (P ∪ Q).erase p = P ∪ Q.erase p := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, hqP | hqQ⟩
        · exact Or.inl hqP
        · exact Or.inr ⟨hne, hqQ⟩
      · rintro (hqP | ⟨hne, hqQ⟩)
        · refine ⟨?_, Or.inl hqP⟩
          intro heq
          subst heq
          exact Finset.disjoint_left.mp hdisj hqP hp
        · exact ⟨hne, Or.inr hqQ⟩
    have hdisj' : Disjoint P (Q.erase p) :=
      hdisj.mono_right (Finset.erase_subset p Q)
    rw [herase, Finset.sum_union hdisj']
    have hwithin : ∑ q ∈ Q.erase p, m {p, q} * f p q = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq' := Finset.mem_erase.mp hq
      rw [pair_eq_zero_of_groupEq m Q hQ hm hp hq'.2 hq'.1.symm, zero_mul]
    rw [hwithin, add_zero]
  have hswap : pair m Q P f = pair m P Q f := by
    rw [pair_comm]
    unfold pair
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr rfl fun q hq => ?_
    dsimp only
    rw [hsymm q (Finset.mem_union_right P hq) p (Finset.mem_union_left Q hp)]
  rw [hpartP, hpartQ, hswap, ← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]

/-- The off-diagonal sum of the constant `1` equals `1`. -/
theorem off_one
    (m : Finset E → ℝ) (R : Finset E)
    (hdeg : ∀ p ∈ R, ∑ q ∈ R, m {p, q} = 2 * m {p})
    (htot : ∑ p ∈ R, m {p} = 2) :
    off m R (fun _ _ => 1) = 1 := by
  unfold off
  have hinner :
      ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * 1 = ∑ p ∈ R, m {p} := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [mul_one]
    exact sum_erase_eq_singleton m R hdeg hp
  rw [hinner, htot, one_div_mul_cancel two_ne_zero]

/-- The off-diagonal sum of `c p + c q` equals the weighted sum of `c`. -/
theorem off_add
    (m : Finset E → ℝ) (R : Finset E)
    (hdeg : ∀ p ∈ R, ∑ q ∈ R, m {p, q} = 2 * m {p})
    (c : E → ℝ) :
    off m R (fun p q => c p + c q) = ∑ p ∈ R, m {p} * c p := by
  unfold off
  have hsplit :
      ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * (c p + c q) =
        (∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * c p) +
          ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * c q := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hleft :
      ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * c p = ∑ p ∈ R, m {p} * c p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_mul, sum_erase_eq_singleton m R hdeg hp]
  have hright :
      ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * c q = ∑ p ∈ R, m {p} * c p := by
    rw [sum_erase_comm R (fun p q => m {p, q} * c q)]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hcomm :
        ∑ p ∈ R.erase q, m {p, q} * c q = ∑ p ∈ R.erase q, m {q, p} * c q :=
      Finset.sum_congr rfl fun p _ => by rw [Finset.pair_comm]
    rw [hcomm, ← Finset.sum_mul, sum_erase_eq_singleton m R hdeg hq]
  rw [hsplit, hleft, hright, ← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]

/-- There is a pair of distinct elements in `R` with value equal to or less than `off m R f`. -/
theorem exists_pair_le_off
    (m : Finset E → ℝ) (R : Finset E)
    (hdeg : ∀ p ∈ R, ∑ q ∈ R, m {p, q} = 2 * m {p})
    (htot : ∑ p ∈ R, m {p} = 2)
    (hm : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → 0 ≤ m {p, q})
    (f : E → E → ℝ) :
    ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ f p q ≤ off m R f := by
  by_contra hnone
  push_neg at hnone
  have hsum_one : ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} = 2 := by
    have hinner : ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} = ∑ p ∈ R, m {p} :=
      Finset.sum_congr rfl fun p hp => sum_erase_eq_singleton m R hdeg hp
    rw [hinner, htot]
  have hpos : ∃ p₀ ∈ R, ∃ q₀ ∈ R.erase p₀, 0 < m {p₀, q₀} := by
    by_contra hle
    push_neg at hle
    have hnonpos : ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} ≤ 0 :=
      Finset.sum_nonpos fun p hp => Finset.sum_nonpos fun q hq => hle p hp q hq
    rw [hsum_one] at hnonpos
    exact (not_le_of_gt (zero_lt_two : (0 : ℝ) < 2)) hnonpos
  obtain ⟨p₀, hp₀, q₀, hq₀, hpos₀⟩ := hpos
  have hle_row : ∀ p ∈ R,
      ∑ q ∈ R.erase p, m {p, q} * off m R f ≤
        ∑ q ∈ R.erase p, m {p, q} * f p q := by
    intro p hp
    refine Finset.sum_le_sum fun q hq => ?_
    have hq' := Finset.mem_erase.mp hq
    exact mul_le_mul_of_nonneg_left
      (le_of_lt (hnone p hp q hq'.2 hq'.1.symm))
      (hm p hp q hq'.2 hq'.1.symm)
  have hlt_row :
      ∑ q ∈ R.erase p₀, m {p₀, q} * off m R f <
        ∑ q ∈ R.erase p₀, m {p₀, q} * f p₀ q := by
    refine Finset.sum_lt_sum ?_ ⟨q₀, hq₀, ?_⟩
    · intro q hq
      have hq' := Finset.mem_erase.mp hq
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (hnone p₀ hp₀ q hq'.2 hq'.1.symm))
        (hm p₀ hp₀ q hq'.2 hq'.1.symm)
    · have hq₀' := Finset.mem_erase.mp hq₀
      exact mul_lt_mul_of_pos_left (hnone p₀ hp₀ q₀ hq₀'.2 hq₀'.1.symm) hpos₀
  have hlt_total :
      ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * off m R f <
        ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * f p q :=
    Finset.sum_lt_sum hle_row ⟨p₀, hp₀, hlt_row⟩
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by
    exact one_div_pos.mpr zero_lt_two
  have hlt_off :
      (1 / 2 : ℝ) * ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * off m R f < off m R f := by
    exact mul_lt_mul_of_pos_left hlt_total hhalf_pos
  have hlhs_eq :
      (1 / 2 : ℝ) * ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * off m R f = off m R f := by
    have hfactor :
        ∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q} * off m R f =
          (∑ p ∈ R, ∑ q ∈ R.erase p, m {p, q}) * off m R f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
    rw [hfactor, hsum_one, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
  rw [hlhs_eq] at hlt_off
  exact lt_irrefl _ hlt_off

#print axioms pair_comm
#print axioms pair_le_add_add_sum
#print axioms pair_eq_zero_of_groupEq
#print axioms off_union_eq_pair
#print axioms off_one
#print axioms off_add
#print axioms exists_pair_le_off

end Main

end TripleMoments
