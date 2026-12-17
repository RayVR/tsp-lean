import ConditionalClique
import MatrixVariance
import Mathlib.Data.Real.StarOrdered

/-!
# Matching moment matrices

The moment matrix `K`, edge matrix `E`, and cut matrix `R` use `OddConditioning.tightMoment`.
Each mixed Boolean map gives a lower bound on the cut matrix.
-/

namespace MatchingMatrices

open Finset OddConditioning ConditionalClique MatrixVariance
open scoped Matrix

noncomputable section

/-- The moment matrix of `OddConditioning.tightMoment` on the family `S`. -/
def K {I T : Type} [DecidableEq I] (k : ℕ) (S : T → Finset (I × I)) : Matrix T T ℝ :=
  Matrix.of fun i j => tightMoment k (S i ∪ S j)

/-- The edge-localized moment matrix for the ordered pair `(u, v)`. -/
def E {I T : Type} [DecidableEq I] (k : ℕ) (S : T → Finset (I × I)) (u v : I) : Matrix T T ℝ :=
  Matrix.of fun i j => tightMoment k (insert (u, v) (S i ∪ S j))

/-- The cut-edge moment matrix for the Boolean map `f`. -/
def R {I T : Type} [Fintype I] [DecidableEq I]
    (k : ℕ) (S : T → Finset (I × I)) (f : I → Bool) : Matrix T T ℝ :=
  ∑ u : I, ∑ v ∈ univ.filter (fun v => f u ≠ f v), E k S u v

/-- A diagonal entry of `K` at an empty set equals one. -/
theorem K_diag_empty {I T : Type} [DecidableEq I]
    (k : ℕ) (S : T → Finset (I × I)) {o : T} (ho : S o = ∅) :
    K k S o o = 1 := by
  simp [K, ho]

/-- Each diagonal edge matrix `E k S u u` equals zero. -/
theorem E_diag {I T : Type} [DecidableEq I]
    (k : ℕ) (S : T → Finset (I × I)) (u : I) :
    E k S u u = 0 := by
  ext i j
  simp [E, tightMoment_loop]

/-- Each edge matrix `E k S u v` is symmetric in its two endpoints. -/
theorem E_swap {I T : Type} [DecidableEq I]
    (k : ℕ) (S : T → Finset (I × I)) (u v : I) :
    E k S u v = E k S v u := by
  ext i j
  simp [E, tightMoment_swap]

/-- For each vertex `u`, the sum of `E k S u v` for all vertices `v` equals `K k S`. -/
theorem sum_E {I T : Type} [Fintype I] [DecidableEq I]
    {k d : ℕ} {S : T → Finset (I × I)}
    (hcard : Fintype.card I = 2 * k + 1)
    (hdeg : 2 * (d + 1) ≤ k)
    (hS : ∀ i, (S i).card ≤ d)
    (u : I) :
    ∑ v : I, E k S u v = K k S := by
  ext i j
  simp only [Matrix.sum_apply, E, K, Matrix.of_apply]
  have hlt : (S i ∪ S j).card < k := by
    have hunion := card_union_le (S i) (S j)
    have hi := hS i
    have hj := hS j
    omega
  exact tightMoment_row hcard (S i ∪ S j) hlt u

private theorem posSemidef_of_psd {α T : Type} [DecidableEq α] [Fintype T]
    {d : ℕ} {M : Finset α → ℝ} {S : T → Finset α}
    (hM : Localizing.PSD d M) (hS : ∀ i, (S i).card ≤ d) :
    (Matrix.of fun i j => M (S i ∪ S j)).PosSemidef := by
  have hHerm : (Matrix.of fun i j => M (S i ∪ S j)).IsHermitian := by
    ext i j
    simp [union_comm]
  refine ⟨hHerm, fun y => ?_⟩
  have h := hM T S y hS
  have hEq :
      star y ⬝ᵥ (Matrix.of fun i j => M (S i ∪ S j)) *ᵥ y =
        ∑ i : T, ∑ j : T, y i * y j * M (S i ∪ S j) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rwa [hEq]

private theorem posSemidef_sum {ι T : Type*} [Fintype T]
    (s : Finset ι) (M : ι → Matrix T T ℝ)
    (hM : ∀ x ∈ s, (M x).PosSemidef) :
    (∑ x ∈ s, M x).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Matrix.PosSemidef.zero : (0 : Matrix T T ℝ).PosSemidef)
  | @insert x s hx ih =>
    rw [sum_insert hx]
    exact (hM x (mem_insert_self x s)).add (ih fun y hy => hM y (mem_insert_of_mem hy))

/-- The moment matrix `K k S` is positive semidefinite. -/
theorem K_posSemidef {I T : Type} [DecidableEq I] [Fintype T]
    {k d : ℕ} {S : T → Finset (I × I)}
    (hpsd : Localizing.PSD d (tightMoment (I := I) k))
    (hS : ∀ i, (S i).card ≤ d) :
    (K k S).PosSemidef :=
  posSemidef_of_psd hpsd hS

/-- Each edge matrix `E k S u v` is positive semidefinite. -/
theorem E_posSemidef {I T : Type} [DecidableEq I] [Fintype T]
    {k d : ℕ} {S : T → Finset (I × I)}
    (hpsd : Localizing.PSD (d + 1) (tightMoment (I := I) k))
    (hS : ∀ i, (S i).card ≤ d)
    (u v : I) :
    (E k S u v).PosSemidef :=
  posSemidef_of_psd (Localizing.psd_insert hpsd (u, v)) hS

/-- The sum of `E k S u v` for a finite set `V` of vertices is positive semidefinite. -/
theorem sum_E_neighbors_posSemidef {I T : Type} [DecidableEq I] [Fintype T]
    {k d : ℕ} {S : T → Finset (I × I)}
    (hpsd : Localizing.PSD (d + 1) (tightMoment (I := I) k))
    (hS : ∀ i, (S i).card ≤ d)
    (u : I) (V : Finset I) :
    (∑ v ∈ V, E k S u v).PosSemidef :=
  posSemidef_sum V (fun v => E k S u v) fun v _ => E_posSemidef hpsd hS u v

/-- The difference between `K k S` and a vertex-set sum of `E k S u v` is positive semidefinite. -/
theorem K_sub_sum_E_neighbors_posSemidef {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    {k d : ℕ} {S : T → Finset (I × I)}
    (hcard : Fintype.card I = 2 * k + 1)
    (hdeg : 2 * (d + 1) ≤ k)
    (hpsd : Localizing.PSD (d + 1) (tightMoment (I := I) k))
    (hS : ∀ i, (S i).card ≤ d)
    (u : I) (V : Finset I) :
    (K k S - ∑ v ∈ V, E k S u v).PosSemidef := by
  have hsplit : K k S = (∑ v ∈ V, E k S u v) + ∑ v ∈ Vᶜ, E k S u v := by
    rw [← sum_E hcard hdeg hS u, sum_add_sum_compl]
  rw [hsplit, add_sub_cancel_left]
  exact sum_E_neighbors_posSemidef hpsd hS u Vᶜ

/-- Each mixed cut has a positive semidefinite witness below the moment and cut matrices.
Its constant entry is `≥ 1/2`. -/
theorem exists_cut_witness {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    {k d : ℕ} {S : T → Finset (I × I)}
    (hcard : Fintype.card I = 2 * k + 1)
    (hdeg : 2 * (d + 1) ≤ k)
    (hpsd : Localizing.PSD (d + 1) (tightMoment (I := I) k))
    (hS : ∀ i, (S i).card ≤ d)
    (f : I → Bool) (hm : ∃ u v, f u ≠ f v)
    (o : T) (ho : S o = ∅) :
    ∃ A : Matrix T T ℝ,
      A.PosSemidef ∧
      (K k S - A).PosSemidef ∧
      (1 / 2 : ℝ) ≤ A o o ∧
      (R k S f - A).PosSemidef := by
  obtain ⟨b, hb⟩ := exists_majority_bool (univ : Finset I) f
  have hminor : ∃ u : I, f u ≠ b := by
    obtain ⟨u, v, huv⟩ := hm
    by_cases hub : f u = b
    · exact ⟨v, fun hvb => huv (hub.trans hvb.symm)⟩
    · exact ⟨u, hub⟩
  obtain ⟨u, hu⟩ := hminor
  let V : Finset I := univ.filter fun v => f u ≠ f v
  let A : Matrix T T ℝ := ∑ v ∈ V, E k S u v
  have hVeq : V = univ.filter fun v => f v = b := by
    ext v
    simp only [V, mem_filter, mem_univ, true_and]
    cases b <;> cases hfu : f u <;> cases hfv : f v <;> simp_all
  have hsum_card :
      (univ.filter fun i => f i = b).card + (univ.filter fun i => f i ≠ b).card =
        (univ : Finset I).card :=
    filter_card_add_filter_neg_card_eq_card (s := (univ : Finset I)) (p := fun i => f i = b)
  have hVcard : k ≤ V.card := by
    rw [hVeq]
    rw [card_univ, hcard] at hsum_card
    omega
  have hEntry : ∀ v ∈ V, E k S u v o o = 1 / (2 * (k : ℝ)) := by
    intro v hv
    have hfv : f u ≠ f v := (mem_filter.mp hv).2
    have huv : u ≠ v := fun h => hfv (congrArg f h)
    have hcond :=
      tightMoment_uncovered_cond hcard (S := (∅ : Finset (I × I)))
        (by simp; omega) (by simp) (by simp [covered]) (by simp [covered]) huv
    have hcov : ((covered (∅ : Finset (I × I)))ᶜ.card - 1 : ℕ) = 2 * k := by
      simp [covered, hcard]
    rw [hcov] at hcond
    simpa [E, ho, Nat.cast_mul, Nat.cast_ofNat] using hcond
  have hAoo : A o o = (V.card : ℝ) * (1 / (2 * (k : ℝ))) := by
    simp only [A, Matrix.sum_apply]
    rw [sum_congr rfl hEntry, sum_const, nsmul_eq_mul]
  have hhalf : (1 / 2 : ℝ) ≤ A o o := by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hVreal : (k : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hVcard
    have hhalf_eq : (1 / 2 : ℝ) = (k : ℝ) * (1 / (2 * (k : ℝ))) := by
      field_simp
    rw [hAoo, hhalf_eq]
    exact mul_le_mul_of_nonneg_right hVreal (by positivity)
  have hRA_eq : R k S f - A =
      ∑ x ∈ univ.erase u, ∑ v ∈ univ.filter (fun v => f x ≠ f v), E k S x v := by
    unfold R
    rw [← add_sum_erase univ (fun x => ∑ v ∈ univ.filter (fun v => f x ≠ f v), E k S x v)
      (mem_univ u)]
    exact add_sub_cancel_left A _
  refine ⟨A, ?_, ?_, hhalf, ?_⟩
  · exact sum_E_neighbors_posSemidef hpsd hS u V
  · exact K_sub_sum_E_neighbors_posSemidef hcard hdeg hpsd hS u V
  · rw [hRA_eq]
    exact posSemidef_sum (univ.erase u)
      (fun x => ∑ v ∈ univ.filter (fun v => f x ≠ f v), E k S x v)
      fun x _ => sum_E_neighbors_posSemidef hpsd hS x _

/-- The variance bound holds for `R k S f` when `f` is mixed and `S o = ∅`. -/
theorem R_variance_bound {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    {k d : ℕ} {S : T → Finset (I × I)}
    (hcard : Fintype.card I = 2 * k + 1)
    (hdeg : 2 * (d + 1) ≤ k)
    (hpsd : Localizing.PSD (d + 1) (tightMoment (I := I) k))
    (hS : ∀ i, (S i).card ≤ d)
    (f : I → Bool) (hm : ∃ u v, f u ≠ f v)
    (o : T) (ho : S o = ∅) :
    ((5 : ℝ) • center (K k S) o + (4 : ℝ) • R k S f - K k S).PosSemidef := by
  obtain ⟨A, hA, hKA, hhalf, hRA⟩ := exists_cut_witness hcard hdeg hpsd hS f hm o ho
  have hvar :=
    variance_bound (K k S) A o (K_posSemidef (Localizing.psd_mono (Nat.le_succ d) hpsd) hS) hA hKA (K_diag_empty k S ho) hhalf
  have hsplit :
      (5 : ℝ) • center (K k S) o + (4 : ℝ) • R k S f - K k S =
        ((5 : ℝ) • center (K k S) o + (4 : ℝ) • A - K k S) +
          (((R k S f - A) + (R k S f - A)) + ((R k S f - A) + (R k S f - A))) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsplit]
  exact hvar.add ((hRA.add hRA).add (hRA.add hRA))

#print axioms K_diag_empty
#print axioms E_diag
#print axioms E_swap
#print axioms sum_E
#print axioms K_posSemidef
#print axioms E_posSemidef
#print axioms sum_E_neighbors_posSemidef
#print axioms K_sub_sum_E_neighbors_posSemidef
#print axioms exists_cut_witness
#print axioms R_variance_bound

end

end MatchingMatrices
