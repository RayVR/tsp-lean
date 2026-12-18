import ArmDetour
import LeafThresholds
import SupportCycles

/-!
# A bound on the gap for each denominator

Threshold prices count each leaf length in one period.
If all prices have the same parity, the cost after the shift is integral.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- Equal parity makes the residual an integer table on the same vertices. -/
theorem SubtourFeasible.even_price_value {x : V → V → ℝ} (hx : SubtourFeasible x)
    (c : V → V → ℕ) (p : V → ℕ) (hpar : ∀ i j, p i % 2 = p j % 2)
    (hle : ∀ i j, p i + p j ≤ 2 * c i j) :
    objective (fun i j => (c i j : ℝ)) x =
      objective (fun i j => ((c i j - (p i + p j) / 2 : ℕ) : ℝ)) x +
      ∑ i, (p i : ℝ) := by
  let f (i j : V) := c i j - (p i + p j) / 2
  have hid (i j : V) : 2 * c i j = 2 * f i j + (p i + p j) := by
    dsimp only [f]
    have := hle i j
    have := hpar i j
    omega
  have heq : 2 * objective (fun i j => (c i j : ℝ)) x =
      2 * objective (fun i j => (f i j : ℝ)) x + 2 * ∑ i, (p i : ℝ) := by
    rw [← objective_ends hx, ← objective_mul, ← objective_mul, ← objective_add]
    congr 1
    funext i j
    exact_mod_cast hid i j
  change _ = objective (fun i j => (f i j : ℝ)) x + _
  linarith

/-- The first unit above a common-parity price requires a zero-residual subtour point. -/
theorem unit_residual (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℕ) (hs : ∀ i j, c i j = c j i)
    (p : V → ℕ) (hpar : ∀ i j, p i % 2 = p j % 2)
    (hle : ∀ i j, p i + p j ≤ 2 * c i j)
    (hcost : objective (fun i j => (c i j : ℝ)) (used U) < (∑ i, (p i : ℝ)) + 1) :
    ∃ x, SubtourFeasible x ∧
      objective (fun i j => (c i j : ℝ)) x = ∑ i, (p i : ℝ) := by
  let f (i j : V) := c i j - (p i + p j) / 2
  have hfs (i j : V) : f i j = f j i := by simp only [f, hs i j, add_comm (p i)]
  have hr (x : V → V → ℝ) (hx : SubtourFeasible x) :=
    SubtourFeasible.even_price_value hx c p hpar hle
  rw [hr _ hu.feasible] at hcost
  obtain ⟨x, hx, hz, _⟩ := below_one hu hn f hfs (by linarith)
  exact ⟨x, hx, by rw [hr x hx, hz, zero_add]⟩

/-- The unrounded split inequality gives a lower bound on each subtour point. -/
theorem arm_floor {x : V → V → ℝ} (hx : SubtourFeasible x)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum L a b + q a + q b)) :
    ((L.card + ∑ i, q i : ℕ) : ℝ) ≤
      k * objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) x := by
  have hle (i j : V) : (lengthSum L i j : ℝ) ≤
      ((armError k q (lengthSum L) i j + lengthSum L i j : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left _ _
  have hh := objective_mono hx hle
  rw [split_value hx, arm_payment hx hk q _ he] at hh
  rw [Nat.cast_add, Nat.cast_sum]
  linarith [split_floor hx L hm]

/-- At a violation, the internal split count plus the gap covers two periods. -/
theorem two_periods (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hf : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ)) :
    2 * k ≤ L.card + (k * ((L.card + ∑ v, q v) ⌈/⌉ k) - (L.card + ∑ v, q v)) := by
  let N := L.card + ∑ i, q i
  let M := N ⌈/⌉ k
  let C := armPrice k q (lengthSum L)
  change objective (fun i j => (C i j : ℝ)) (used U) < (M : ℝ) at hf
  change 2 * k ≤ L.card + (k * M - N)
  by_contra! hlt
  have hM : 0 < M := by
    have h := (objective_nonneg_of_entries hu.feasible
      (fun i j => Nat.cast_nonneg (α := ℝ) (C i j))).trans_lt hf
    exact_mod_cast h
  have hp : ∃ p : V → ℕ, (∑ i, p i) + 1 = M ∧ (∀ i j, p i % 2 = p j % 2) ∧
      ∀ i j, p i + p j ≤ 2 * C i j := by
    by_cases h : 2 ≤ M
    · have hmass : k * (M - 2) < ∑ i, q i := by
        have heq : k * (M-2) + k * 2 = k * M := by rw [← mul_add, Nat.sub_add_cancel h]
        dsimp only [N] at hlt
        omega
      obtain ⟨a, ha, heq, hpar⟩ :=
        SubtourFeasible.exists_threshold hu.feasible hk q (lengthSum L) he M h hf hmass
      exact ⟨_, heq, hpar, thresholdPrice_pair hk q _ he ha⟩
    · exact ⟨fun _ => 0, by simp [show M = 1 by omega], fun _ _ => rfl, by simp⟩
  obtain ⟨p, hp, hpar, hprice⟩ := hp
  have hp' : (∑ i, (p i : ℝ)) + 1 = (M : ℝ) := by exact_mod_cast hp
  obtain ⟨x, hx, hxval⟩ := unit_residual hu hn C (arm_symmetric k L q) p hpar hprice
    (by rw [hp']; exact hf)
  have hl := arm_floor hx hk L q hm he
  rw [hxval] at hl
  have hN : N ≤ k * ∑ i, p i := by exact_mod_cast hl
  have hbound : M ≤ ∑ i, p i := (ceilDiv_le_iff_le_mul hk).mpr hN
  omega

#print axioms SubtourFeasible.even_price_value
#print axioms unit_residual
#print axioms arm_floor
#print axioms two_periods
end
end HalfCuts
