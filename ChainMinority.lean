import ChainExpose

/-!
Row limits on a vertex set `A` in `TerminalChains`.
The functions `m` and `H` obey row sums, symmetry, and nonnegativity on small sets.
When `m S = 0` for `S.card ≤ A.card`, `H S` is equal to `0`.
If `m` obeys a linear lower limit on `A` when `0 < m S`, `H` obeys that limit at `∅`.
-/

namespace TerminalChains
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem row_eq_ite_of_mem_or_swap
    {g : Finset (V × V) → ℝ} {S : Finset (V × V)} {u y : V}
    (hmem : (u, y) ∈ S ∨ (y, u) ∈ S)
    (hsum : ∑ v : V, g (insert (u, v) S) = g S)
    (hsymm : g (insert (u, y) S) = g (insert (y, u) S))
    (hnonneg : ∀ v : V, 0 ≤ g (insert (u, v) S)) :
    ∀ v : V, g (insert (u, v) S) = if v = y then g S else 0 := by
  have hy : g (insert (u, y) S) = g S := by
    rcases hmem with h | h
    · rw [insert_eq_of_mem h]
    · rw [hsymm, insert_eq_of_mem h]
  have hsplit := Finset.add_sum_erase univ (fun v => g (insert (u, v) S)) (mem_univ y)
  have herase : ∑ v ∈ univ.erase y, g (insert (u, v) S) = 0 := by
    linarith
  intro v
  by_cases hv : v = y
  · subst hv
    simp [hy]
  · simp only [hv, ↓reduceIte]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hnonneg z).mp herase v
      (mem_erase.mpr ⟨hv, mem_univ v⟩)

private theorem cross_mul_eq_of_guard
    {m H : Finset (V × V) → ℝ} {S : Finset (V × V)} {u : V}
    (hguard : Guard id S u 1)
    (hm_sum : ∑ v : V, m (insert (u, v) S) = m S)
    (hH_sum : ∑ v : V, H (insert (u, v) S) = H S)
    (hm_symm : ∀ v : V, m (insert (u, v) S) = m (insert (v, u) S))
    (hH_symm : ∀ v : V, H (insert (u, v) S) = H (insert (v, u) S))
    (hm_nonneg : ∀ v : V, 0 ≤ m (insert (u, v) S))
    (hH_nonneg : ∀ v : V, 0 ≤ H (insert (u, v) S)) :
    ∀ v : V, H (insert (u, v) S) * m S = m (insert (u, v) S) * H S := by
  rcases hguard with ⟨y, hmem, _⟩
  have hm_eq := row_eq_ite_of_mem_or_swap hmem hm_sum (hm_symm y) hm_nonneg
  have hH_eq := row_eq_ite_of_mem_or_swap hmem hH_sum (hH_symm y) hH_nonneg
  intro v
  rw [hm_eq v, hH_eq v]
  split_ifs <;> ring

private theorem row_sum_weighted_sub
    (A : Finset V) (H : Finset (V × V) → ℝ) (w : V → V → ℝ) (c : ℝ)
    (hH_sum : ∀ S, S.card ≤ A.card → ∀ u, ∑ v : V, H (insert (u, v) S) = H S)
    {S : Finset (V × V)} (hS : S.card < A.card * 1) (x : V) :
    ∑ y : V, ((∑ u ∈ A, ∑ v : V, w u v * H (insert (u, v) (insert (x, y) S))) -
        c * H (insert (x, y) S)) =
      (∑ u ∈ A, ∑ v : V, w u v * H (insert (u, v) S)) - c * H S := by
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ y : V, c * H (insert (x, y) S) = c * H S := by
    rw [← Finset.mul_sum, hH_sum S (by omega) x]
  have h1 :
      ∑ y : V, ∑ u ∈ A, ∑ v : V, w u v * H (insert (u, v) (insert (x, y) S)) =
        ∑ u ∈ A, ∑ v : V, w u v * H (insert (u, v) S) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hcard : (insert (u, v) S).card ≤ A.card := by
      have hle := card_insert_le (u, v) S
      omega
    calc
      ∑ y : V, H (insert (u, v) (insert (x, y) S))
          = ∑ y : V, H (insert (x, y) (insert (u, v) S)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.insert_comm]
      _ = H (insert (u, v) S) := hH_sum (insert (u, v) S) hcard x
  rw [h1, h2]

/-- If `m` obeys the linear lower limit on `A` when `S.card ≤ A.card` and `0 < m S`,
`H` obeys the same limit at `∅`. -/
theorem transfer_row_constraint
    (A : Finset V) (m H : Finset (V × V) → ℝ)
    (hm_sum : ∀ S, S.card ≤ A.card → ∀ u, ∑ v : V, m (insert (u, v) S) = m S)
    (hH_sum : ∀ S, S.card ≤ A.card → ∀ u, ∑ v : V, H (insert (u, v) S) = H S)
    (hm_symm : ∀ S, S.card ≤ A.card → ∀ u v, m (insert (u, v) S) = m (insert (v, u) S))
    (hH_symm : ∀ S, S.card ≤ A.card → ∀ u v, H (insert (u, v) S) = H (insert (v, u) S))
    (hm_nonneg : ∀ S, S.card ≤ A.card + 1 → 0 ≤ m S)
    (hH_nonneg : ∀ S, S.card ≤ A.card + 1 → 0 ≤ H S)
    (habs : ∀ S, S.card ≤ A.card → m S = 0 → H S = 0)
    (w : V → V → ℝ) (c : ℝ)
    (hineq : ∀ S, S.card ≤ A.card → 0 < m S →
      c * m S ≤ ∑ u ∈ A, ∑ v : V, w u v * m (insert (u, v) S)) :
    c * H ∅ ≤ ∑ u ∈ A, ∑ v : V, w u v * H {(u, v)} := by
  let F : Finset (V × V) → ℝ := fun S =>
    (∑ u ∈ A, ∑ v : V, w u v * H (insert (u, v) S)) - c * H S
  by_contra hlt
  push_neg at hlt
  have hF0 : F ∅ < 0 := by
    have hsing : ∀ u v : V, insert (u, v) (∅ : Finset (V × V)) = {(u, v)} := fun _ _ => rfl
    simp only [F, hsing]
    linarith
  have hFsum : ∀ S, S.card < A.card * 1 → ∀ x, ∑ y : V, F (insert (x, y) S) = F S :=
    fun S hS x => row_sum_weighted_sub A H w c hH_sum hS x
  obtain ⟨S, hScard, hFS, hguard⟩ := exists_guard_set id A 1 F hF0 hFsum
  have hScard' : S.card ≤ A.card := by omega
  have hH_ge : 0 ≤ H S := hH_nonneg S (by omega)
  have hm_ge : 0 ≤ m S := hm_nonneg S (by omega)
  have hH_ins_ge : ∀ u v : V, 0 ≤ H (insert (u, v) S) := fun u v =>
    hH_nonneg (insert (u, v) S) (by have hle := card_insert_le (u, v) S; omega)
  have hm_ins_ge : ∀ u v : V, 0 ≤ m (insert (u, v) S) := fun u v =>
    hm_nonneg (insert (u, v) S) (by have hle := card_insert_le (u, v) S; omega)
  by_cases hH0 : H S = 0
  · have hH_ins_zero : ∀ u v : V, H (insert (u, v) S) = 0 := by
      intro u v
      have hsum0 : ∑ z : V, H (insert (u, z) S) = 0 := by
        rw [hH_sum S hScard' u, hH0]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hH_ins_ge u z).mp hsum0 v (mem_univ v)
    have hFzero : F S = 0 := by
      simp [F, hH_ins_zero, hH0]
    linarith
  · have hm_ne : m S ≠ 0 := fun hm0 => hH0 (habs S hScard' hm0)
    have hm_pos : 0 < m S := lt_of_le_of_ne hm_ge (Ne.symm hm_ne)
    have hineqS : c * m S ≤ ∑ u ∈ A, ∑ v : V, w u v * m (insert (u, v) S) :=
      hineq S hScard' hm_pos
    have hmul : (c * m S) * H S ≤ (∑ u ∈ A, ∑ v : V, w u v * m (insert (u, v) S)) * H S :=
      mul_le_mul_of_nonneg_right hineqS hH_ge
    have hrhs :
        (∑ u ∈ A, ∑ v : V, w u v * m (insert (u, v) S)) * H S =
          (∑ u ∈ A, ∑ v : V, w u v * H (insert (u, v) S)) * m S := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcross := cross_mul_eq_of_guard (hguard u hu)
        (hm_sum S hScard' u) (hH_sum S hScard' u)
        (hm_symm S hScard' u) (hH_symm S hScard' u)
        (hm_ins_ge u) (hH_ins_ge u) v
      calc
        w u v * m (insert (u, v) S) * H S
            = w u v * (m (insert (u, v) S) * H S) := by ring
        _ = w u v * (H (insert (u, v) S) * m S) := by rw [← hcross]
        _ = w u v * H (insert (u, v) S) * m S := by ring
    have hF_nonneg : 0 ≤ F S * m S := by
      have hFmul : F S * m S =
          (∑ u ∈ A, ∑ v : V, w u v * H (insert (u, v) S)) * m S - (c * m S) * H S := by
        dsimp only [F]
        ring
      linarith
    have hF_neg : F S * m S < 0 := mul_neg_of_neg_of_pos hFS hm_pos
    linarith

#print axioms transfer_row_constraint

end TerminalChains
