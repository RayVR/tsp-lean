import CutObjectives
import TwoBits
import AtomicParity

namespace OddMatching

open Finset FractionalCuts CutObjectives

noncomputable section

/-- Each linear objective preserves finite mixtures. -/
theorem Mixture.objective_eq {W I : Type} [Fintype W] [Fintype I]
    (p : I → ℝ) (M : I → W → W → ℝ) (x c : W → W → ℝ)
    (hvalue : ∀ a b, (∑ i, p i * M i a b) = x a b) :
    objective c x = ∑ i, p i * objective c (M i) := by
  have he : x = fun a b => ∑ i, p i * M i a b :=
    funext fun a => funext fun b => (hvalue a b).symm
  rw [objective_comm, he, objective_sum c univ (fun i a b => p i * M i a b)]
  exact sum_congr rfl fun i _ => by rw [objective_mul, objective_comm (M i)]

private theorem ceil_le_integer {L : ℝ} {z : ℕ} (h : L ≤ z) :
    (⌈L⌉ : ℝ) ≤ z := by
  have hz : ⌈L⌉ ≤ (z : ℤ) := Int.ceil_le.mpr h
  exact_mod_cast hz

/-- The ceiling of a lower bound for all atomic costs is a lower bound on the mixture. -/
theorem Mixture.round {W : Type} [Fintype W] [DecidableEq W]
    {x : W → W → ℝ} (hx : Mixture x) (c : W → W → ℕ)
    (hs : ∀ i j, c i j = c j i) (L : ℝ)
    (h : ∀ y, Atom y → L ≤ objective (fun u v => (c u v : ℝ)) y) :
    (⌈L⌉ : ℤ) ≤ objective (fun u v => (c u v : ℝ)) x := by
  rcases hx with ⟨I, hI, p, M, hp, hsum, hM, hvalue⟩
  let C : W → W → ℝ := fun u v => (c u v : ℝ)
  have hobj : objective C x = ∑ i, p i * objective C (M i) :=
    Mixture.objective_eq p M x C hvalue
  have hcost (i : I) : (⌈L⌉ : ℝ) ≤ objective C (M i) := by
    obtain ⟨n, hn⟩ := (hM i).even_cost c hs
    have hbase : L ≤ (2 * n : ℕ) := by
      norm_num
      rw [← hn]
      simpa [C] using h (M i) (hM i)
    have hceil := ceil_le_integer hbase
    rw [hn]
    norm_num at hceil ⊢
    exact hceil
  calc
    (⌈L⌉ : ℤ) = ((⌈L⌉ : ℤ) : ℝ) := rfl
    _ = ∑ i, p i * (⌈L⌉ : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i, p i * objective C (M i) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hcost i) (hp i)
    _ = objective C x := hobj.symm

/-- The ceiling bound also holds for two marked edges with mean weight one. -/
theorem Mixture.round_marked {W : Type} [Fintype W] [DecidableEq W]
    {x : W → W → ℝ} (hx : Mixture x) (c : W → W → ℕ)
    (hs : ∀ i j, c i j = c j i) (a b d e : W)
    (ha : x a b = 1) (hb : x d e = 1) (r t L : ℝ)
    (h : ∀ y, Atom y → L ≤ objective (fun u v => (c u v : ℝ)) y +
      r * (y a b - 1) + t * (y d e - 1)) :
    (⌈L⌉ : ℤ) ≤ objective (fun u v => (c u v : ℝ)) x := by
  rcases hx with ⟨I, hI, p, M, hp, hsum, hM, hvalue⟩
  let C : W → W → ℝ := fun u v => (c u v : ℝ)
  let A : I → Bool := fun i => decide (M i a b = 2)
  let B : I → Bool := fun i => decide (M i d e = 2)
  have hA (i : I) : M i a b = if A i then 2 else 0 := by
    rcases (hM i).entries a b with hzero | htwo
    · simp [A, hzero]
    · simp [A, htwo]
  have hB (i : I) : M i d e = if B i then 2 else 0 := by
    rcases (hM i).entries d e with hzero | htwo
    · simp [B, hzero]
    · simp [B, htwo]
  have hAmean : (∑ i, p i * (if A i then 2 else 0)) = 1 := by
    calc
      _ = ∑ i, p i * M i a b := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hA]
      _ = x a b := hvalue a b
      _ = 1 := ha
  have hBmean : (∑ i, p i * (if B i then 2 else 0)) = 1 := by
    calc
      _ = ∑ i, p i * M i d e := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hB]
      _ = x d e := hvalue d e
      _ = 1 := hb
  choose q hq using fun i => (hM i).even_cost c hs
  have hpair (i j : I) (hAi : A i ≠ A j) (hBi : B i ≠ B j) :
      (⌈L⌉ : ℝ) ≤ (q i : ℝ) + q j := by
    have hAsum : M i a b + M j a b = 2 := by
      rw [hA, hA]
      cases hia : A i <;> cases hja : A j <;> simp_all
    have hBsum : M i d e + M j d e = 2 := by
      rw [hB, hB]
      cases hib : B i <;> cases hjb : B j <;> simp_all
    have hi := h (M i) (hM i)
    have hj := h (M j) (hM j)
    rw [hq i] at hi
    rw [hq j] at hj
    have hmarkA : r * (M i a b - 1) + r * (M j a b - 1) = 0 := by
      calc
        _ = r * (M i a b + M j a b - 2) := by ring
        _ = 0 := by rw [hAsum]; ring
    have hmarkB : t * (M i d e - 1) + t * (M j d e - 1) = 0 := by
      calc
        _ = t * (M i d e + M j d e - 2) := by ring
        _ = 0 := by rw [hBsum]; ring
    have hbase : L ≤ ((q i + q j : ℕ) : ℝ) := by
      push_cast
      linarith
    have hceil := ceil_le_integer hbase
    push_cast at hceil
    exact hceil
  have htwo := two_bits p hp hsum A B hAmean hBmean
    (fun i => (q i : ℝ)) (⌈L⌉ : ℝ) hpair
  have hobj : objective C x = ∑ i, p i * objective C (M i) :=
    Mixture.objective_eq p M x C hvalue
  calc
    (⌈L⌉ : ℤ) = ((⌈L⌉ : ℤ) : ℝ) := rfl
    _ ≤ 2 * ∑ i, p i * (q i : ℝ) := htwo
    _ = ∑ i, p i * objective C (M i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hq i]
      ring
    _ = objective C x := hobj.symm

#print axioms Mixture.objective_eq
#print axioms Mixture.round
#print axioms Mixture.round_marked

end
end OddMatching
