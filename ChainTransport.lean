import ChainTest

/-!
An involutive permutation `σ` that keeps `m` equal connects the `weighted` edge sum at `j` to the sum at `σ j`.
The upper limit uses the sum at `σ j` and the difference between `weighted R y m ∅` and the cross term.
-/

namespace TerminalChains
open Finset

section Algebraic

variable {V T : Type} [DecidableEq V] [Fintype T]

private theorem image_prodCongr_involutive {σ : Equiv.Perm V}
    (hσ : Function.Involutive σ) (S : Finset (V × V)) :
    (S.image (σ.prodCongr σ)).image (σ.prodCongr σ) = S := by
  rw [image_image]
  have hid : (σ.prodCongr σ ∘ σ.prodCongr σ : V × V → V × V) = id := by
    funext p
    cases p with
    | mk a b =>
      change (σ (σ a), σ (σ b)) = (a, b)
      rw [hσ a, hσ b]
  rw [hid, image_id]

private theorem quad_expand (R : T → Finset (V × V)) (y : T → ℝ)
    (σ : Equiv.Perm V) (M : Finset (V × V) → ℝ) (a b : ℝ) :
    (∑ p : Bool × T, ∑ q : Bool × T,
        (if p.1 then b * y p.2 else a * y p.2) *
          (if q.1 then b * y q.2 else a * y q.2) *
          M ((if p.1 then (R p.2).image (σ.prodCongr σ) else R p.2) ∪
            (if q.1 then (R q.2).image (σ.prodCongr σ) else R q.2))) =
      a ^ 2 * (∑ i : T, ∑ l : T, y i * y l * M (R i ∪ R l)) +
        2 * a * b * (∑ i : T, ∑ l : T, y i * y l * M ((R i).image (σ.prodCongr σ) ∪ R l)) +
        b ^ 2 * (∑ i : T, ∑ l : T,
          y i * y l * M ((R i).image (σ.prodCongr σ) ∪ (R l).image (σ.prodCongr σ))) := by
  let R' : T → Finset (V × V) := fun i => (R i).image (σ.prodCongr σ)
  have hsplit :
      (∑ p : Bool × T, ∑ q : Bool × T,
          (if p.1 then b * y p.2 else a * y p.2) *
            (if q.1 then b * y q.2 else a * y q.2) *
            M ((if p.1 then R' p.2 else R p.2) ∪ (if q.1 then R' q.2 else R q.2))) =
        (∑ i : T, ∑ l : T, (b * y i) * (b * y l) * M (R' i ∪ R' l)) +
          (∑ i : T, ∑ l : T, (b * y i) * (a * y l) * M (R' i ∪ R l)) +
          ((∑ i : T, ∑ l : T, (a * y i) * (b * y l) * M (R i ∪ R' l)) +
            (∑ i : T, ∑ l : T, (a * y i) * (a * y l) * M (R i ∪ R l))) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      sum_add_distrib]
    ring
  have hTT :
      (∑ i : T, ∑ l : T, (b * y i) * (b * y l) * M (R' i ∪ R' l)) =
        b ^ 2 * ∑ i : T, ∑ l : T, y i * y l * M (R' i ∪ R' l) := by
    simp_rw [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  have hTF :
      (∑ i : T, ∑ l : T, (b * y i) * (a * y l) * M (R' i ∪ R l)) =
        a * b * ∑ i : T, ∑ l : T, y i * y l * M (R' i ∪ R l) := by
    simp_rw [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  have hFT :
      (∑ i : T, ∑ l : T, (a * y i) * (b * y l) * M (R i ∪ R' l)) =
        a * b * ∑ i : T, ∑ l : T, y i * y l * M (R' i ∪ R l) := by
    rw [sum_comm]
    simp_rw [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    rw [union_comm]
    ring
  have hFF :
      (∑ i : T, ∑ l : T, (a * y i) * (a * y l) * M (R i ∪ R l)) =
        a ^ 2 * ∑ i : T, ∑ l : T, y i * y l * M (R i ∪ R l) := by
    simp_rw [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  change (∑ p : Bool × T, ∑ q : Bool × T,
      (if p.1 then b * y p.2 else a * y p.2) *
        (if q.1 then b * y q.2 else a * y q.2) *
        M ((if p.1 then R' p.2 else R p.2) ∪ (if q.1 then R' q.2 else R q.2))) = _
  rw [hsplit, hTT, hTF, hFT, hFF]
  ring

private theorem quad_nonneg {d : ℕ} {R : T → Finset (V × V)} (y : T → ℝ)
    (σ : Equiv.Perm V) {M : Finset (V × V) → ℝ}
    (hM : Localizing.PSD d M) (hR : ∀ i, (R i).card ≤ d) (a b : ℝ) :
    0 ≤ a ^ 2 * (∑ i : T, ∑ l : T, y i * y l * M (R i ∪ R l)) +
      2 * a * b * (∑ i : T, ∑ l : T, y i * y l * M ((R i).image (σ.prodCongr σ) ∪ R l)) +
      b ^ 2 * (∑ i : T, ∑ l : T,
        y i * y l * M ((R i).image (σ.prodCongr σ) ∪ (R l).image (σ.prodCongr σ))) := by
  rw [← quad_expand R y σ M a b]
  refine hM (Bool × T)
    (fun p => if p.1 then (R p.2).image (σ.prodCongr σ) else R p.2)
    (fun p => if p.1 then b * y p.2 else a * y p.2) ?_
  rintro ⟨c, i⟩
  cases c
  · exact hR i
  · dsimp only
    rw [if_pos rfl, card_image_of_injective _ (σ.prodCongr σ).injective]
    exact hR i

private theorem weighted_singleton (R : T → Finset (V × V)) (y : T → ℝ)
    (m : Finset (V × V) → ℝ) (e : V × V) :
    weighted R y m {e} = ∑ i : T, ∑ l : T, y i * y l * m (insert e (R i ∪ R l)) := by
  rw [weighted_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [← insert_empty_eq, insert_union, empty_union]

private theorem weighted_empty (R : T → Finset (V × V)) (y : T → ℝ)
    (m : Finset (V × V) → ℝ) :
    weighted R y m ∅ = ∑ i : T, ∑ l : T, y i * y l * m (R i ∪ R l) := by
  rw [weighted_eq]
  simp only [empty_union]

private theorem weighted_singleton_nonneg {d : ℕ} {R : T → Finset (V × V)} {y : T → ℝ}
    {m : Finset (V × V) → ℝ}
    (hpsd : Localizing.PSD (d + 1) m) (hR : ∀ i, (R i).card ≤ d) (e : V × V) :
    0 ≤ weighted R y m {e} := by
  rw [weighted_singleton]
  exact Localizing.psd_insert hpsd e T R y hR

private theorem weighted_singleton_zero_of_insert_zero {d : ℕ} {R : T → Finset (V × V)}
    {y : T → ℝ} {m : Finset (V × V) → ℝ}
    (hR : ∀ i, (R i).card ≤ d) {e : V × V}
    (hz : ∀ S : Finset (V × V), S.card ≤ 2 * d → m (insert e S) = 0) :
    weighted R y m {e} = 0 := by
  rw [weighted_singleton]
  refine sum_eq_zero fun i _ => sum_eq_zero fun l _ => ?_
  have hcard : (R i ∪ R l).card ≤ 2 * d := by
    have h1 := card_union_le (R i) (R l)
    have hi := hR i
    have hl := hR l
    omega
  rw [hz _ hcard, mul_zero]

private theorem sum_row_bilinear [Fintype V] {d : ℕ} {m : Finset (V × V) → ℝ}
    (hrow : ∀ S : Finset (V × V), S.card ≤ 2 * d → ∀ u : V, ∑ v : V, m (insert (u, v) S) = m S)
    (P Q : T → Finset (V × V)) (y : T → ℝ)
    (hP : ∀ i, (P i).card ≤ d) (hQ : ∀ i, (Q i).card ≤ d) (u : V) :
    (∑ v : V, ∑ i : T, ∑ l : T, y i * y l * m (insert (u, v) (P i ∪ Q l))) =
      ∑ i : T, ∑ l : T, y i * y l * m (P i ∪ Q l) := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_sum]
  have hcard : (P i ∪ Q l).card ≤ 2 * d := by
    have h1 := card_union_le (P i) (Q l)
    have hi := hP i
    have hl := hQ l
    omega
  rw [hrow _ hcard u]

private theorem image_weighted_singleton {R : T → Finset (V × V)} {y : T → ℝ}
    {m : Finset (V × V) → ℝ} {σ : Equiv.Perm V}
    (hσ_inv : Function.Involutive σ)
    (hmσ : ∀ S : Finset (V × V), m (S.image (σ.prodCongr σ)) = m S)
    {j k : V} (hσj : σ j = k) (u : V) :
    (∑ i : T, ∑ l : T,
        y i * y l *
          m (insert (j, u) ((R i).image (σ.prodCongr σ) ∪ (R l).image (σ.prodCongr σ)))) =
      weighted R y m {(k, σ u)} := by
  rw [weighted_singleton]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  congr 1
  rw [← hmσ (insert (j, u) ((R i).image (σ.prodCongr σ) ∪ (R l).image (σ.prodCongr σ)))]
  rw [image_insert, image_union, image_prodCongr_involutive hσ_inv,
    image_prodCongr_involutive hσ_inv]
  change m (insert (σ j, σ u) (R i ∪ R l)) = m (insert (k, σ u) (R i ∪ R l))
  rw [hσj]

private theorem sum_shifted_le {d : ℕ} {R : T → Finset (V × V)} {y : T → ℝ}
    {m : Finset (V × V) → ℝ} {τ : V → V} {k : V} {σ : Equiv.Perm V} {A : Finset V}
    (hpsd : Localizing.PSD (d + 1) m)
    (hR : ∀ i, (R i).card ≤ d)
    (hdiag : ∀ S : Finset (V × V), S.card ≤ 2 * d → ∀ u : V, m (insert (u, u) S) = 0)
    (hτ0 : ∀ S : Finset (V × V), S.card ≤ 2 * d → ∀ u : V, m (insert (u, τ u) S) = 0)
    (hA : ∀ u ∈ A, σ u ∈ A ∨ σ u = k ∨ σ u = τ k) :
    ∑ u ∈ A, weighted R y m {(k, σ u)} ≤ ∑ u ∈ A, weighted R y m {(k, u)} := by
  let A' := A.filter (fun u => σ u ∈ A)
  have hfilt :
      ∑ u ∈ A, weighted R y m {(k, σ u)} = ∑ u ∈ A', weighted R y m {(k, σ u)} := by
    symm
    refine sum_subset (filter_subset _ A) fun u hu hnu => ?_
    have hnot : σ u ∉ A := by
      intro hmem
      exact hnu (mem_filter.mpr ⟨hu, hmem⟩)
    rcases hA u hu with hmem | hkk | hkτ
    · exact (hnot hmem).elim
    · rw [hkk]
      exact weighted_singleton_zero_of_insert_zero hR fun S hS => hdiag S hS k
    · rw [hkτ]
      exact weighted_singleton_zero_of_insert_zero hR fun S hS => hτ0 S hS k
  have himg :
      ∑ u ∈ A', weighted R y m {(k, σ u)} = ∑ w ∈ A'.image σ, weighted R y m {(k, w)} := by
    symm
    exact sum_image fun u _ v _ huv => σ.injective huv
  have hsub : A'.image σ ⊆ A := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hu).2
  rw [hfilt, himg]
  exact sum_le_sum_of_subset_of_nonneg hsub fun w _ _ =>
    weighted_singleton_nonneg hpsd hR (k, w)

end Algebraic

section Transport

variable {V T : Type} [Fintype V] [Fintype T] [DecidableEq V]

/-- An involutive permutation `σ` where `σ j = k` gives an upper limit for the `weighted` edge sum at `j` on `A`. -/
theorem weighted_transport (R : T → Finset (V × V)) (y : T → ℝ)
    (m : Finset (V × V) → ℝ) {d : ℕ} {τ : V → V} {j k : V} {σ : Equiv.Perm V}
    (A : Finset V)
    (hpsd : Localizing.PSD (d + 1) m)
    (hR : ∀ i, (R i).card ≤ d)
    (hrow : ∀ S : Finset (V × V), S.card ≤ 2 * d → ∀ u : V, ∑ v : V, m (insert (u, v) S) = m S)
    (hdiag : ∀ S : Finset (V × V), S.card ≤ 2 * d → ∀ u : V, m (insert (u, u) S) = 0)
    (hτ0 : ∀ S : Finset (V × V), S.card ≤ 2 * d → ∀ u : V, m (insert (u, τ u) S) = 0)
    (hσ_inv : Function.Involutive σ)
    (hσj : σ j = k)
    (hmσ : ∀ S : Finset (V × V), m (S.image (σ.prodCongr σ)) = m S)
    (hA : ∀ u ∈ A, σ u ∈ A ∨ σ u = k ∨ σ u = τ k) :
    let H := weighted R y m
    let C := ∑ i : T, ∑ l : T, y i * y l * m ((R i).image (σ.prodCongr σ) ∪ R l)
    ∑ u ∈ A, H {(j, u)} ≤ 2 * ∑ u ∈ A, H {(k, u)} + 4 * (H ∅ - C) := by
  intro H C
  let R' : T → Finset (V × V) := fun i => (R i).image (σ.prodCongr σ)
  have hR' : ∀ i, (R' i).card ≤ d := fun i => by
    dsimp only [R']
    rw [card_image_of_injective _ (σ.prodCongr σ).injective]
    exact hR i
  let diff (v : V) : ℝ :=
    (∑ i : T, ∑ l : T, y i * y l * m (insert (j, v) (R i ∪ R l))) -
      2 * (∑ i : T, ∑ l : T, y i * y l * m (insert (j, v) (R' i ∪ R l))) +
      (∑ i : T, ∑ l : T, y i * y l * m (insert (j, v) (R' i ∪ R' l)))
  have hdiff_nonneg : ∀ v : V, 0 ≤ diff v := by
    intro v
    have hq := quad_nonneg y σ (Localizing.psd_insert hpsd (j, v)) hR 1 (-1)
    have heq :
        diff v =
          1 ^ 2 * (∑ i : T, ∑ l : T, y i * y l * m (insert (j, v) (R i ∪ R l))) +
            2 * 1 * (-1) * (∑ i : T, ∑ l : T, y i * y l * m (insert (j, v) (R' i ∪ R l))) +
            (-1) ^ 2 * (∑ i : T, ∑ l : T, y i * y l * m (insert (j, v) (R' i ∪ R' l))) := by
      dsimp only [diff]
      ring
    rw [heq]
    exact hq
  have hpt : ∀ u : V, H {(j, u)} ≤ 2 * H {(k, σ u)} + 2 * diff u := by
    intro u
    have hq := quad_nonneg y σ (Localizing.psd_insert hpsd (j, u)) hR 1 (-2)
    have h1 : H {(j, u)} = ∑ i : T, ∑ l : T, y i * y l * m (insert (j, u) (R i ∪ R l)) :=
      weighted_singleton R y m (j, u)
    have h2 :
        (∑ i : T, ∑ l : T, y i * y l * m (insert (j, u) (R' i ∪ R' l))) = H {(k, σ u)} :=
      image_weighted_singleton hσ_inv hmσ hσj u
    have halg :
        2 * H {(k, σ u)} + 2 * diff u - H {(j, u)} =
          1 ^ 2 * (∑ i : T, ∑ l : T, y i * y l * m (insert (j, u) (R i ∪ R l))) +
            2 * 1 * (-2) * (∑ i : T, ∑ l : T, y i * y l * m (insert (j, u) (R' i ∪ R l))) +
            (-2) ^ 2 * (∑ i : T, ∑ l : T, y i * y l * m (insert (j, u) (R' i ∪ R' l))) := by
      rw [h1, ← h2]
      dsimp only [diff]
      ring
    exact sub_nonneg.mp (halg ▸ hq)
  have hdiff_univ : ∑ v : V, diff v = 2 * (H ∅ - C) := by
    have h1 := sum_row_bilinear hrow R R y hR hR j
    have h2 := sum_row_bilinear hrow R' R y hR' hR j
    have h3 := sum_row_bilinear hrow R' R' y hR' hR' j
    have h3' : (∑ i : T, ∑ l : T, y i * y l * m (R' i ∪ R' l)) = H ∅ := by
      dsimp only [H]
      rw [weighted_empty]
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
      congr 1
      rw [← image_union]
      exact hmσ (R i ∪ R l)
    have h1' : (∑ i : T, ∑ l : T, y i * y l * m (R i ∪ R l)) = H ∅ :=
      (weighted_empty R y m).symm
    have hsum :
        ∑ v : V, diff v =
          (∑ v : V, ∑ i : T, ∑ l : T, y i * y l * m (insert (j, v) (R i ∪ R l))) -
            2 * (∑ v : V, ∑ i : T, ∑ l : T, y i * y l * m (insert (j, v) (R' i ∪ R l))) +
            (∑ v : V, ∑ i : T, ∑ l : T, y i * y l * m (insert (j, v) (R' i ∪ R' l))) := by
      dsimp only [diff]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hsum, h1, h2, h3, h1', h3']
    change H ∅ - 2 * C + H ∅ = 2 * (H ∅ - C)
    ring
  have hdiff_A : ∑ u ∈ A, diff u ≤ 2 * (H ∅ - C) := by
    rw [← hdiff_univ]
    exact sum_le_univ_sum_of_nonneg hdiff_nonneg
  have hshift : ∑ u ∈ A, H {(k, σ u)} ≤ ∑ u ∈ A, H {(k, u)} :=
    sum_shifted_le hpsd hR hdiag hτ0 hA
  calc
    ∑ u ∈ A, H {(j, u)}
        ≤ ∑ u ∈ A, (2 * H {(k, σ u)} + 2 * diff u) :=
          sum_le_sum fun u _ => hpt u
    _ = 2 * (∑ u ∈ A, H {(k, σ u)}) + 2 * (∑ u ∈ A, diff u) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (∑ u ∈ A, H {(k, u)}) + 2 * (2 * (H ∅ - C)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hshift (by norm_num))
            (mul_le_mul_of_nonneg_left hdiff_A (by norm_num))
    _ = 2 * ∑ u ∈ A, H {(k, u)} + 4 * (H ∅ - C) := by
          ring

end Transport

#print axioms weighted_transport

end TerminalChains
