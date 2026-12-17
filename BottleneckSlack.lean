import PerturbedSingleLinkageLaws
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Data.Nat.Log

namespace BottleneckSlack

variable {V : Type*}

/-- Simple graph of edges between different vertices with cost not more than `s`. -/
def thresholdGraph (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (s : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ c i j ≤ s
  symm _ _ h := ⟨h.1.symm, by rw [hsym]; exact h.2⟩
  loopless _ h := h.1 rfl

/-- A `Reach` witness gives a walk with a maximum of `Fintype.card V - 1` links. -/
theorem reach_to_path [Fintype V] (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) {s : ℝ} {i j : V}
    (h : PerturbedSingleLinkage.Reach c s i j) :
    ∃ p : (thresholdGraph c hsym s).Walk i j, p.length ≤ Fintype.card V - 1 := by
  classical
  have hreach : (thresholdGraph c hsym s).Reachable i j := by
    induction h with
    | refl => exact .refl _
    | @step b z _ hle ih =>
      by_cases hbz : b = z
      · subst hbz
        exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨hbz, hle⟩)
  obtain ⟨w⟩ := hreach
  exact ⟨w.toPath.1, Nat.le_sub_one_of_lt w.toPath.2.length_lt⟩

private theorem chain_le_pow {c : V → V → ℝ} {s δ : ℝ} {f : ℕ → V}
    (hdiag : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ max (c i j) (c j k) + δ)
    (hs : 0 ≤ s) :
    ∀ (k : ℕ) {a b : ℕ}, a ≤ b → b - a ≤ 2 ^ k →
      (∀ t, a ≤ t → t < b → c (f t) (f (t + 1)) ≤ s) →
      c (f a) (f b) ≤ s + (k : ℝ) * δ
  | 0, a, b, hab, hlen, hstep => by
    rcases (by omega : b = a ∨ b = a + 1) with rfl | rfl
    · simp [hdiag, hs]
    · simpa using hstep a le_rfl (Nat.lt_succ_self a)
  | k + 1, a, b, hab, hlen, hstep => by
    let m := (a + b) / 2
    have h1 : c (f a) (f m) ≤ s + (k : ℝ) * δ :=
      chain_le_pow hdiag htri hs k (by omega)
        (by rw [pow_succ] at hlen; omega) (fun t h1 h2 => hstep t h1 (by omega))
    have h2 : c (f m) (f b) ≤ s + (k : ℝ) * δ :=
      chain_le_pow hdiag htri hs k (by omega)
        (by rw [pow_succ] at hlen; omega) (fun t h1 h2 => hstep t (by omega) h2)
    have h3 := htri (f a) (f m) (f b)
    have h4 : max (c (f a) (f m)) (c (f m) (f b)) ≤ s + (k : ℝ) * δ := max_le h1 h2
    push_cast
    linarith

/-- A threshold walk gives an upper limit on the cost between its endpoints. -/
theorem walk_cost_le (c : V → V → ℝ) {s δ : ℝ}
    (hsym : ∀ i j, c i j = c j i)
    (hdiag : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ max (c i j) (c j k) + δ)
    (hs : 0 ≤ s) {i j : V} (p : (thresholdGraph c hsym s).Walk i j) :
    c i j ≤ s + (Nat.clog 2 p.length : ℝ) * δ := by
  have h := chain_le_pow (f := p.getVert) hdiag htri hs (Nat.clog 2 p.length)
    (Nat.zero_le p.length) (by simpa using Nat.le_pow_clog Nat.one_lt_two p.length)
    (fun t _ ht => (p.adj_getVert_succ ht).2)
  simpa using h

/-- The bottleneck cost is not more than the direct cost. -/
theorem bottleneck_le (c : V → V → ℝ)
    (hnn : ∀ i j, 0 ≤ c i j) (i j : V) :
    PerturbedSingleLinkage.bottleneck c i j ≤ c i j :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hnn i j, .step (.refl i) le_rfl⟩

/-- The direct cost is not more than the bottleneck cost plus the logarithmic slack. -/
theorem cost_le_bottleneck_add [Fintype V] (c : V → V → ℝ) (δ : ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hdiag : ∀ i, c i i = 0)
    (hnn : ∀ i j, 0 ≤ c i j)
    (hδ : 0 ≤ δ)
    (htri : ∀ i j k, c i k ≤ max (c i j) (c j k) + δ)
    (i j : V) :
    c i j ≤ PerturbedSingleLinkage.bottleneck c i j +
      (Nat.clog 2 (Fintype.card V - 1) : ℝ) * δ := by
  refine sub_le_iff_le_add.mp ?_
  refine le_csInf ⟨c i j, hnn i j, .step (.refl i) le_rfl⟩ ?_
  rintro s ⟨hs, hreach⟩
  obtain ⟨p, hlen⟩ := reach_to_path c hsym hreach
  have hwalk := walk_cost_le c hsym hdiag htri hs p
  have hlog : (Nat.clog 2 p.length : ℝ) * δ ≤
      (Nat.clog 2 (Fintype.card V - 1) : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.clog_mono_right 2 hlen)) hδ
  linarith

/-- Lower and upper limits on the bottleneck cost for a finite approximate ultrametric. -/
theorem bottleneck_slack [Fintype V] (c : V → V → ℝ) (δ : ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hdiag : ∀ i, c i i = 0)
    (hnn : ∀ i j, 0 ≤ c i j)
    (hδ : 0 ≤ δ)
    (htri : ∀ i j k, c i k ≤ max (c i j) (c j k) + δ)
    (i j : V) :
    PerturbedSingleLinkage.bottleneck c i j ≤ c i j ∧
      c i j ≤ PerturbedSingleLinkage.bottleneck c i j +
        (Nat.clog 2 (Fintype.card V - 1) : ℝ) * δ :=
  ⟨bottleneck_le c hnn i j, cost_le_bottleneck_add c δ hsym hdiag hnn hδ htri i j⟩

#print axioms reach_to_path
#print axioms walk_cost_le
#print axioms bottleneck_le
#print axioms cost_le_bottleneck_add
#print axioms bottleneck_slack

end BottleneckSlack
