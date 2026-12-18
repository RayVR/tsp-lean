import TripleWeights
import TourHull

/-!
# A parity obstruction for integral triple tensors

An explicit tensor on eight cities satisfies all symmetric triple constraints.
Its unordered weights cannot be a mixture of integral unordered tensors.
-/

namespace TripleParity

open Finset Set FractionalCuts
noncomputable section

abbrev City := Fin 8

abbrev inLeft (v : City) : Prop := v.val < 3

def left : Finset City := Finset.univ.filter inLeft

def leftCount (a b c : City) : ℕ :=
  (if inLeft a then 1 else 0) +
    (if inLeft b then 1 else 0) +
      if inLeft c then 1 else 0

def tensorN (a b c : City) : ℕ :=
  if a = b ∨ a = c ∨ b = c then 0
  else if leftCount a b c = 3 then 2
  else if leftCount a b c = 1 then 1
  else 0

def tensor (a b c : City) : ℝ := (tensorN a b c : ℝ) / 12

private theorem tensorN_arms : ∀ a b c, tensorN a b c = tensorN a c b := by decide

private theorem tensorN_centers : ∀ a b c, tensorN a b c = tensorN b a c := by decide

private theorem tensorN_diag : ∀ a b, tensorN a b b = 0 := by decide

private theorem tensorN_degree : ∀ v, ∑ a, ∑ b, tensorN v a b = 24 := by decide

set_option maxRecDepth 10000 in
private theorem tensorN_sparse : ∀ S : Finset City, 2 ≤ S.card → S ≠ Finset.univ →
    (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, tensorN a b c) ≤
      24 * (S.card - 2) := by decide

theorem tensor_weights : TripleWeights tensor := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    unfold tensor
    positivity
  · intro a b c
    unfold tensor
    rw [tensorN_arms]
  · intro a b c
    unfold tensor
    rw [tensorN_centers]
  · intro a b
    simp [tensor, tensorN_diag]
  · intro v
    change ∑ a, ∑ b, (tensorN v a b : ℝ) / 12 = 2
    simp only [← Finset.sum_div, ← Nat.cast_sum, tensorN_degree]
    norm_num
  · intro S hS hproper
    have hs := tensorN_sparse S hS hproper
    have hsub : 2 ≤ S.card := hS
    change (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
      (tensorN a b c : ℝ) / 12) ≤ 2 * ((S.card : ℝ) - 2)
    simp only [← Finset.sum_div, ← Nat.cast_sum]
    have hs' : ((∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        tensorN a b c : ℕ) : ℝ) ≤ 24 * (S.card - 2) := by exact_mod_cast hs
    have hcast : (((S.card - 2 : ℕ) : ℝ)) = (S.card : ℝ) - 2 := by
      rw [Nat.cast_sub hsub]
      norm_num
    norm_num at hs' ⊢
    rw [← hcast]
    linarith

abbrev Triple := {T : Finset City // T.card = 3}

def unorderedDegree (q : Triple → ℕ) (v : City) : ℕ :=
  ∑ T, if v ∈ T.1 then q T else 0

def IntegralTriple (W : City → City → City → ℝ) : Prop :=
  TripleWeights W ∧
    ∃ q : Triple → ℕ,
      (∀ T, tripleMass W T.1 = 2 * (q T : ℝ)) ∧
      ∀ v, unorderedDegree q v = 3

def integralTensors : Set (City → City → City → ℝ) :=
  {W | IntegralTriple W}

private theorem tensor_zero_of_even_left {a b c : City}
    (hd : a ≠ b) (he : a ≠ c) (hf : b ≠ c)
    (h : Even (leftCount a b c)) : tensor a b c = 0 := by
  unfold tensor tensorN
  rw [if_neg (by aesop)]
  have hc : leftCount a b c ≤ 3 := by
    unfold leftCount
    split_ifs <;> omega
  have hne3 : leftCount a b c ≠ 3 := by
    intro hh
    rw [hh] at h
    obtain ⟨d, hd⟩ := h
    omega
  have hne1 : leftCount a b c ≠ 1 := by
    intro hh
    rw [hh] at h
    obtain ⟨d, hd⟩ := h
    omega
  simp [hne3, hne1]

private theorem leftCount_eq_card {a b c : City}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    leftCount a b c = ({a, b, c} ∩ left : Finset City).card := by
  by_cases ha : inLeft a <;> by_cases hb : inLeft b <;> by_cases hc : inLeft c <;>
    simp [leftCount, left, ha, hb, hc, hab, hac, hbc]

set_option maxHeartbeats 1000000 in
private theorem tripleMass_tensor_zero (T : Triple)
    (h : Even (T.1 ∩ left).card) : tripleMass tensor T.1 = 0 := by
  unfold tripleMass
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  apply sum_eq_zero
  intro c hc
  by_cases hab : a = b
  · subst b
    simp [tensor, tensorN]
  by_cases hac : a = c
  · subst c
    simp [tensor, tensorN]
  by_cases hbc : b = c
  · subst c
    simp [tensor, tensorN]
  have hset : ({a, b, c} : Finset City) = T.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hb
      exact Finset.mem_singleton.mp hx ▸ hc
    rw [T.2]
    simp [hab, hac, hbc]
  have hcount : leftCount a b c = (T.1 ∩ left).card := by
    rw [← hset]
    exact leftCount_eq_card hab hac hbc
  apply tensor_zero_of_even_left hab hac hbc
  simpa [hcount] using h

private theorem no_supported_integral
    {W : City → City → City → ℝ}
    (hW : IntegralTriple W)
    (hz : ∀ T : Triple, Even (T.1 ∩ left).card → tripleMass W T.1 = 0) : False := by
  obtain ⟨_, q, hmass, hdegree⟩ := hW
  have hqzero (T : Triple) (h : Even (T.1 ∩ left).card) : q T = 0 := by
    have hm := hmass T
    rw [hz T h] at hm
    norm_num at hm
    exact_mod_cast hm
  have htotal : ∑ T, q T = 8 := by
    have h : (∑ v, unorderedDegree q v) = ∑ _v : City, 3 :=
      sum_congr rfl fun v _ => hdegree v
    simp only [unorderedDegree] at h
    rw [sum_comm] at h
    have hinner (T : Triple) : (∑ v, if v ∈ T.1 then q T else 0) = 3 * q T := by
      calc
        (∑ v, if v ∈ T.1 then q T else 0) = T.1.card * q T := by
          simp [Nat.mul_comm]
        _ = 3 * q T := by rw [T.2]
    simp_rw [hinner] at h
    have h3 : 3 * (∑ T, q T) = 24 := by
      rw [Finset.mul_sum]
      calc
        ∑ T, 3 * q T = ∑ _v : City, 3 := h
        _ = 24 := by norm_num
    clear h
    omega
  have hleft : ∑ T, q T * (T.1 ∩ left).card = 9 := by
    have h : (∑ v ∈ left, unorderedDegree q v) = ∑ _v ∈ left, 3 :=
      sum_congr rfl fun v _ => hdegree v
    simp only [unorderedDegree] at h
    rw [sum_comm] at h
    have hinner (T : Triple) :
        (∑ v ∈ left, if v ∈ T.1 then q T else 0) =
          q T * (T.1 ∩ left).card := by
      calc
        (∑ v ∈ left, if v ∈ T.1 then q T else 0) =
            (left ∩ T.1).card * q T := by simp [Nat.mul_comm]
        _ = q T * (T.1 ∩ left).card := by
          rw [Nat.mul_comm, Finset.inter_comm]
    simp_rw [hinner] at h
    norm_num [left, inLeft, Fin.sum_univ_succ] at h
    exact h
  have hterm (T : Triple) :
      (q T * (T.1 ∩ left).card) % 2 = q T % 2 := by
    rcases Nat.even_or_odd (T.1 ∩ left).card with he | ho
    · rw [hqzero T he]
      simp
    rw [Nat.odd_iff] at ho
    rw [Nat.mul_mod, ho]
    omega
  have hparity (F : Finset Triple) :
      (∑ T ∈ F, q T * (T.1 ∩ left).card) % 2 =
        (∑ T ∈ F, q T) % 2 := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert T F hTF ih =>
      simp only [sum_insert hTF]
      simp [Nat.add_mod, hterm, ih]
  have hp := hparity Finset.univ
  simp only [sum_filter, Finset.mem_univ, if_true] at hp
  rw [hleft, htotal] at hp
  norm_num at hp

/-- The explicit tensor is not a mixture of integral unordered tensors. -/
theorem tensor_not_integral_hull : tensor ∉ convexHull ℝ integralTensors := by
  intro hconv
  rw [mem_convexHull_iff_exists_fintype] at hconv
  obtain ⟨I, hI, p, W, hp, hsum, hW, hvalue⟩ := hconv
  letI : Fintype I := hI
  have hpositive : ∃ i, 0 < p i := by
    by_contra h
    push_neg at h
    have hz (i : I) : p i = 0 := le_antisymm (h i) (hp i)
    simp [hz] at hsum
  obtain ⟨i, hi⟩ := hpositive
  apply no_supported_integral (hW i)
  intro T heven
  unfold tripleMass
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  apply sum_eq_zero
  intro c hc
  by_cases hab : a = b
  · subst b
    calc
      W i a a c = W i a c a := (hW i).1.arms a a c
      _ = W i c a a := (hW i).1.centers a c a
      _ = 0 := (hW i).1.diag c a
  by_cases hac : a = c
  · subst c
    calc
      W i a b a = W i b a a := (hW i).1.centers a b a
      _ = 0 := (hW i).1.diag b a
  by_cases hbc : b = c
  · subst c
    exact (hW i).1.diag a b
  have hset : ({a, b, c} : Finset City) = T.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hb
      exact Finset.mem_singleton.mp hx ▸ hc
    rw [T.2]
    simp [hab, hac, hbc]
  have hcount : leftCount a b c = (T.1 ∩ left).card := by
    rw [← hset]
    exact leftCount_eq_card hab hac hbc
  have htarget : tensor a b c = 0 :=
    tensor_zero_of_even_left hab hac hbc (by simpa [hcount] using heven)
  have havg := congrFun (congrFun (congrFun hvalue a) b) c
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, htarget] at havg
  have hnonneg (j : I) : 0 ≤ p j * W j a b c :=
    mul_nonneg (hp j) ((hW j).1.nonneg a b c)
  have hle : p i * W i a b c ≤ ∑ j, p j * W j a b c :=
    single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  rw [havg] at hle
  nlinarith [(hW i).1.nonneg a b c]

#print axioms tensor_weights
#print axioms tensor_not_integral_hull

end
end TripleParity
