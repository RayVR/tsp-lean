import DirectedLimits
import Mathlib.Data.Nat.Sqrt

/-!
# Asymptotic directed tour gaps for three hierarchies

This file gives one sequence of directed metric tables.
The size increases at each step `i`.
At index `i`, the tour gap is more than `2 - 1 / (i + 1)`.
The Sherali-Adams and Lovász-Schrijver `N_+` levels obey `(n i) ^ i ≤ (t i) ^ (i + 1)`.
The sum-of-squares order obeys `(n i) ^ i ≤ (r i) ^ (2 * (i + 1))`.
-/

namespace DirectedGap
open TSPRealTours

private structure Stage (i : ℕ) where
  V : Type
  iF : Fintype V
  iD : DecidableEq V
  iN : Nontrivial V
  t : ℕ
  r : ℕ
  c : V → V → ℝ
  y : Finset (V × V) → ℝ
  z : Finset (V × V) → ℝ
  card_ge : i + 3 ≤ @Fintype.card V iF
  t_ge : i + 1 ≤ t
  r_ge : i + 1 ≤ r
  t_pow : (@Fintype.card V iF) ^ i ≤ t ^ (i + 1)
  r_pow : (@Fintype.card V iF) ^ i ≤ r ^ (2 * (i + 1))
  diag : ∀ u, c u u = 0
  sep : ∀ u v, u ≠ v → 1 ≤ c u v
  tri : ∀ u v w, c u w ≤ c u v + c v w
  sa :
    letI := iF
    letI := iD
    DirectedSA t y
  sos :
    letI := iF
    letI := iD
    DirectedSOS r z
  nplus :
    letI := iF
    letI := iD
    NPlus t 1 (fun u v => y {(u, v)})
  agree : ∀ U, U.card ≤ t + 1 → U.card ≤ 2 * r → y U = z U
  pos :
    letI := iF
    0 < ∑ u, ∑ v, c u v * y {(u, v)}
  gap :
    letI := iF
    ∀ a l, IsTour a l →
      (2 - 1 / ((i : ℝ) + 1)) * (∑ u, ∑ v, c u v * y {(u, v)}) < pathCost c a l a

private def Stage.size {i : ℕ} (s : Stage i) : ℕ :=
  @Fintype.card s.V s.iF

private theorem exists_stage (i m : ℕ) : ∃ s : Stage i, m ≤ s.size := by
  have hi : (1 : ℝ) ≤ (i : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hinv_pos : 0 < 1 / ((i : ℝ) + 1) := by positivity
  have hinv_le : 1 / ((i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hi
  have hρ0 : 0 ≤ 2 - 1 / ((i : ℝ) + 1) := by linarith
  have hρ2 : 2 - 1 / ((i : ℝ) + 1) < 2 := by linarith
  obtain ⟨K, hK, hall⟩ := standard_gap hρ0 hρ2
  let N : ℕ := m + (i + 3) + K * (i + 1) ^ 2 + K * ((4 * K) ^ i) ^ 2
  obtain ⟨V, iF, iD, iN, c, hnN, h0, h1, htri, hlevels⟩ := hall N
  let n : ℕ := Fintype.card V
  let t : ℕ := n / K
  let r : ℕ := Nat.sqrt (n / K)
  have hKpos : 0 < K := by omega
  have hKt : K * t ≤ n := Nat.mul_div_le n K
  have hr2_le_t : r ^ 2 ≤ t := by
    simpa [r, t, sq] using Nat.sqrt_le (n / K)
  have hKr2 : K * r ^ 2 ≤ n := (Nat.mul_le_mul_left K hr2_le_t).trans hKt
  have hi1_sq_le_t : (i + 1) ^ 2 ≤ t := by
    refine (Nat.le_div_iff_mul_le hKpos).mpr ?_
    rw [mul_comm]
    dsimp [n, N] at hnN ⊢
    omega
  have hr_ge : i + 1 ≤ r := Nat.le_sqrt.mpr (by simpa [sq] using hi1_sq_le_t)
  have hr1 : 1 ≤ r := by omega
  have hr_le_r2 : r ≤ r ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left r (by omega)
  have hr_le_t : r ≤ t := hr_le_r2.trans hr2_le_t
  have ht_ge : i + 1 ≤ t := hr_ge.trans hr_le_t
  have h4K_sq_le_t : ((4 * K) ^ i) ^ 2 ≤ t := by
    refine (Nat.le_div_iff_mul_le hKpos).mpr ?_
    rw [mul_comm]
    dsimp [n, N] at hnN ⊢
    omega
  have h4K_le_r : (4 * K) ^ i ≤ r := Nat.le_sqrt.mpr (by simpa [sq] using h4K_sq_le_t)
  have h2K_le_t : (2 * K) ^ i ≤ t :=
    calc
      (2 * K) ^ i ≤ (4 * K) ^ i := Nat.pow_le_pow_left (by omega) i
      _ ≤ r := h4K_le_r
      _ ≤ t := hr_le_t
  have hn_lt : n < K * (t + 1) := Nat.lt_mul_div_succ n hKpos
  have hn_le_2Kt : n ≤ (2 * K) * t := by
    have ht1 : t + 1 ≤ 2 * t := by omega
    calc
      n ≤ K * (t + 1) := Nat.le_of_lt hn_lt
      _ ≤ K * (2 * t) := Nat.mul_le_mul_left K ht1
      _ = (2 * K) * t := by ring
  have ht_pow : n ^ i ≤ t ^ (i + 1) :=
    calc
      n ^ i ≤ ((2 * K) * t) ^ i := Nat.pow_le_pow_left hn_le_2Kt i
      _ = (2 * K) ^ i * t ^ i := mul_pow (2 * K) t i
      _ ≤ t * t ^ i := Nat.mul_le_mul_right (t ^ i) h2K_le_t
      _ = t ^ (i + 1) := by rw [pow_succ']
  have ht_lt : t < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (n / K)
  have ht1_le : t + 1 ≤ 4 * r ^ 2 := by
    have hr2 : r + 1 ≤ 2 * r := by omega
    calc
      t + 1 ≤ (r + 1) * (r + 1) := ht_lt
      _ ≤ (2 * r) * (2 * r) := Nat.mul_le_mul hr2 hr2
      _ = 4 * r ^ 2 := by ring
  have hn_le_4Kr2 : n ≤ (4 * K) * r ^ 2 :=
    calc
      n ≤ K * (t + 1) := Nat.le_of_lt hn_lt
      _ ≤ K * (4 * r ^ 2) := Nat.mul_le_mul_left K ht1_le
      _ = (4 * K) * r ^ 2 := by ring
  have h4K_le_r2 : (4 * K) ^ i ≤ r ^ 2 := h4K_le_r.trans hr_le_r2
  have hr_pow : n ^ i ≤ r ^ (2 * (i + 1)) :=
    calc
      n ^ i ≤ ((4 * K) * r ^ 2) ^ i := Nat.pow_le_pow_left hn_le_4Kr2 i
      _ = (4 * K) ^ i * (r ^ 2) ^ i := mul_pow (4 * K) (r ^ 2) i
      _ ≤ r ^ 2 * (r ^ 2) ^ i := Nat.mul_le_mul_right ((r ^ 2) ^ i) h4K_le_r2
      _ = (r ^ 2) ^ (i + 1) := by ring
      _ = r ^ (2 * (i + 1)) := by rw [← pow_mul]
  obtain ⟨y, z, hsa, hsos, hnplus, hagree, hpos, hgap⟩ := hlevels t r hr1 hKt hKr2
  refine ⟨⟨V, iF, iD, iN, t, r, c, y, z, ?_, ht_ge, hr_ge, ht_pow, hr_pow,
    h0, h1, htri, hsa, hsos, hnplus, hagree, hpos, hgap⟩, ?_⟩
  · dsimp [N] at hnN
    omega
  · dsimp [Stage.size, N] at hnN ⊢
    omega

private noncomputable def chooseStage (i m : ℕ) : {s : Stage i // m ≤ s.size} :=
  ⟨Classical.choose (exists_stage i m), Classical.choose_spec (exists_stage i m)⟩

private noncomputable def seq : ∀ i : ℕ, Stage i
  | 0 => (chooseStage 0 0).1
  | i + 1 => (chooseStage (i + 1) ((seq i).size + 1)).1

private theorem seq_strictMono : StrictMono (fun i => (seq i).size) :=
  strictMono_nat_of_lt_succ fun i => by
    simpa [seq] using (chooseStage (i + 1) ((seq i).size + 1)).2

/-- Give one sequence of directed metric tables with a larger size at each index `i`.
At index `i`, the gap is more than `2 - 1 / (i + 1)` and the levels obey the power bounds. -/
theorem standard_sequence :
    ∃ (V : ℕ → Type) (iF : ∀ i, Fintype (V i)) (iD : ∀ i, DecidableEq (V i))
      (n t r : ℕ → ℕ)
      (c : ∀ i, V i → V i → ℝ)
      (y z : ∀ i, Finset (V i × V i) → ℝ),
      StrictMono n ∧
      ∀ i,
        letI := iF i
        letI := iD i
        n i = Fintype.card (V i) ∧
        i + 3 ≤ n i ∧
        i + 1 ≤ t i ∧
        i + 1 ≤ r i ∧
        (n i) ^ i ≤ (t i) ^ (i + 1) ∧
        (n i) ^ i ≤ (r i) ^ (2 * (i + 1)) ∧
        Nontrivial (V i) ∧
        (∀ u, c i u u = 0) ∧
        (∀ u v, u ≠ v → 1 ≤ c i u v) ∧
        (∀ u v w, c i u w ≤ c i u v + c i v w) ∧
        DirectedSA (t i) (y i) ∧
        DirectedSOS (r i) (z i) ∧
        NPlus (t i) 1 (fun u v => y i {(u, v)}) ∧
        (∀ U, U.card ≤ t i + 1 → U.card ≤ 2 * r i → y i U = z i U) ∧
        0 < (∑ u, ∑ v, c i u v * y i {(u, v)}) ∧
        ∀ a l, IsTour a l →
          (2 - 1 / ((i : ℝ) + 1)) * (∑ u, ∑ v, c i u v * y i {(u, v)}) <
            pathCost (c i) a l a := by
  refine ⟨fun i => (seq i).V, fun i => (seq i).iF, fun i => (seq i).iD,
    fun i => (seq i).size, fun i => (seq i).t, fun i => (seq i).r,
    fun i => (seq i).c, fun i => (seq i).y, fun i => (seq i).z,
    seq_strictMono, fun i => ?_⟩
  letI := (seq i).iF
  letI := (seq i).iD
  exact ⟨rfl, (seq i).card_ge, (seq i).t_ge, (seq i).r_ge, (seq i).t_pow, (seq i).r_pow,
    (seq i).iN, (seq i).diag, (seq i).sep, (seq i).tri, (seq i).sa, (seq i).sos,
    (seq i).nplus, (seq i).agree, (seq i).pos, (seq i).gap⟩

#print axioms standard_sequence

end DirectedGap
