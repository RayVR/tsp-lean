import ChainMarks

/-!
Negative edge sets for `Guard` in `TerminalChains`.
The guard condition for `P` implies the condition for each superset `Q`.
If `F ∅ < 0` and each row sum below `A.card * d` is equal to `F S`, a set `P` with `F P < 0` gives `Guard τ P x d` for each `x ∈ A`.
-/

namespace TerminalChains
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The guard condition for `P` implies the condition for each superset `Q`. -/
theorem guard_mono {τ : V → V} {P Q : Finset (V × V)} (hPQ : P ⊆ Q)
    {x : V} {d : ℕ} (h : Guard τ P x d) : Guard τ Q x d := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    rcases h with ⟨y, hxy, hy⟩
    exact ⟨y, hxy.imp (fun h1 => hPQ h1) (fun h2 => hPQ h2), ih hy⟩

private theorem exists_insert_neg {F : Finset (V × V) → ℝ} {S : Finset (V × V)} {u : V}
    (hS : F S < 0) (hsum : ∑ v : V, F (insert (u, v) S) = F S) :
    ∃ v : V, F (insert (u, v) S) < 0 := by
  by_contra h
  push_neg at h
  have hnonneg : 0 ≤ ∑ v : V, F (insert (u, v) S) :=
    Finset.sum_nonneg fun v _ => h v
  exact not_le_of_gt hS (hsum ▸ hnonneg)

private theorem exists_guard_extend
    (τ : V → V) (F : Finset (V × V) → ℝ) (B : ℕ)
    (hsum : ∀ S, S.card < B → ∀ u, ∑ v : V, F (insert (u, v) S) = F S)
    (k : ℕ) :
    ∀ (S : Finset (V × V)) (x : V),
      S.card + k ≤ B → F S < 0 →
        ∃ P : Finset (V × V), S ⊆ P ∧ P.card ≤ S.card + k ∧ F P < 0 ∧ Guard τ P x k := by
  induction k with
  | zero =>
    intro S x _ hFS
    exact ⟨S, Subset.rfl, by simp, hFS, trivial⟩
  | succ k ih =>
    intro S x hcard hFS
    have hlt : S.card < B := by omega
    obtain ⟨y, hy⟩ := exists_insert_neg hFS (hsum S hlt x)
    let S' := insert (x, y) S
    have hS'card : S'.card ≤ S.card + 1 := card_insert_le (x, y) S
    have hS'B : S'.card + k ≤ B := by omega
    obtain ⟨P, hS'P, hPcard, hFP, hguard⟩ := ih S' (τ y) hS'B hy
    refine ⟨P, (subset_insert (x, y) S).trans hS'P, by omega, hFP, ?_⟩
    exact ⟨y, Or.inl (hS'P (mem_insert_self (x, y) S)), hguard⟩

/-- There is a set `P` with `P.card ≤ A.card * d` and `F P < 0` that gives `Guard τ P x d`
for each `x ∈ A`. -/
theorem exists_guard_set
    (τ : V → V) (A : Finset V) (d : ℕ) (F : Finset (V × V) → ℝ)
    (h0 : F ∅ < 0)
    (hsum : ∀ S, S.card < A.card * d → ∀ u, ∑ v, F (insert (u, v) S) = F S) :
    ∃ P : Finset (V × V), P.card ≤ A.card * d ∧ F P < 0 ∧ ∀ x ∈ A, Guard τ P x d := by
  induction A using Finset.induction with
  | empty =>
    exact ⟨∅, by simp, h0, by simp⟩
  | @insert a s ha ih =>
    have hcard_ins : (insert a s).card * d = s.card * d + d := by
      rw [card_insert_of_not_mem ha, Nat.succ_mul]
    have hsum_s : ∀ S, S.card < s.card * d → ∀ u, ∑ v, F (insert (u, v) S) = F S := by
      intro S hS u
      exact hsum S (by omega) u
    obtain ⟨P₀, hP₀card, hP₀neg, hP₀guard⟩ := ih hsum_s
    obtain ⟨P, hsub, hPcard, hPneg, hPa⟩ :=
      exists_guard_extend τ F ((insert a s).card * d) hsum d P₀ a (by omega) hP₀neg
    refine ⟨P, by omega, hPneg, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hxs
    · exact hPa
    · exact guard_mono hsub (hP₀guard x hxs)

#print axioms guard_mono
#print axioms exists_guard_set

end TerminalChains
