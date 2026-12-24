import GirthPrice.Capacity
import GirthPrice.Factors
import RepairTours
import RegularGraphPoint

/-!
# Tours from two complementary even rows
-/

namespace RailBridge.Uniform
open Finset TSPRealTours FractionalCuts
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Nontrivial V] {g : E → V × V}

/-- The extra repairs use only edges of S. The same tours work for all metrics. -/
theorem pair_cost {q d : ℕ} (o : V) (hall : Connected g univ)
    {X : Finset E} (he : EvenState g X) (hf : EvenState g (univ \ X))
    (S : Finset E) (z : E → ℕ) (hz : ∑ e, z e ≤ d)
    (hout : ∀ e ∉ S, z e = 0)
    (hr : ∀ P, q * (repairRank g X P + repairRank g (univ \ X) P) ≤
      P.card + ∑ e ∈ P, z e) :
    ∃ l : Fin q × Bool → List V, (∀ a, IsTour o (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ top : ℝ, 0 ≤ top → (∀ e ∈ S, c (g e).1 (g e).2 ≤ top) →
      (∑ a, pathCost c o (l a) o) ≤
        2 * (q + 2 : ℝ) * objective c (graphPoint 4 g) + 2 * d * top := by
  let T : Bool → Finset E := fun b => if b then X else univ \ X
  let rows : Fin q × Bool → Finset E := fun a => T a.2
  let b : E → ℕ := fun e => q + 2 + 2 * z e
  have hcopies (e : E) : copies rows e = q := by
    rw [copies, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    by_cases hxe : e ∈ X
    · simp [rows, T, hxe]
    · simp [rows, T, hxe]
  have hrows : ∀ a, EvenState g (rows a) := by
    rintro ⟨i, j⟩
    cases j <;> simp [rows, T, he, hf]
  have hcap (e : E) : copies rows e ≤ b e := by
    rw [hcopies]
    simp only [b]
    omega
  have hrank (P : Finset E) :
      (∑ a, repairRank g (rows a) P) ≤ ∑ e ∈ P, (b e - copies rows e) / 2 := by
    have h := hr P
    have hlhs : (∑ a, repairRank g (rows a) P) =
        q * (repairRank g X P + repairRank g (univ \ X) P) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      simp [rows, T]
    rw [hlhs]
    rw [show (∑ e ∈ P, (b e - copies rows e) / 2) = P.card + ∑ e ∈ P, z e by
      calc
        _ = ∑ e ∈ P, (1 + z e) := by
          apply sum_congr rfl
          intro e _
          rw [hcopies]
          simp only [b]
          omega
        _ = _ := by simp [sum_add_distrib]]
    exact h
  obtain ⟨l, hl, hcost⟩ := repair_tours (S := rows) (b := b) o hall hrows hcap hrank
  refine ⟨l, hl, fun c hs hd hn ht top htop hS => ?_⟩
  have hc := hcost c hs hd hn ht
  have hzprice : ∑ e, (z e : ℝ) * c (g e).1 (g e).2 ≤ d * top := by
    calc
      _ = ∑ e ∈ S, (z e : ℝ) * c (g e).1 (g e).2 := by
        symm
        apply sum_subset (subset_univ S)
        intro e _ heS
        rw [hout e heS]
        simp
      _ ≤ ∑ e ∈ S, (z e : ℝ) * top := by
        apply sum_le_sum
        intro e heS
        exact mul_le_mul_of_nonneg_left (hS e heS) (by positivity)
      _ ≤ d * top := by
        rw [← sum_mul]
        have hzS : ∑ e ∈ S, z e ≤ d :=
          (sum_le_univ_sum_of_nonneg fun e => Nat.zero_le (z e)).trans hz
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hzS) htop
  rw [graphPoint_cost _ _ _ hs]
  calc
    (∑ a, pathCost c o (l a) o) ≤ ∑ e, (b e : ℝ) * c (g e).1 (g e).2 := hc
    _ = ∑ e, ((q + 2 : ℝ) * c (g e).1 (g e).2 +
          2 * (z e : ℝ) * c (g e).1 (g e).2) := by
      apply sum_congr rfl
      intro e _
      simp only [b, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul]
      ring
    _ = (q + 2 : ℝ) * ∑ e, c (g e).1 (g e).2 +
          2 * ∑ e, (z e : ℝ) * c (g e).1 (g e).2 := by
      rw [sum_add_distrib, ← mul_sum]
      simp_rw [mul_assoc]
      rw [← mul_sum]
    _ ≤ (q + 2 : ℝ) * ∑ e, c (g e).1 (g e).2 + 2 * (d * top) := by
      gcongr
    _ = 2 * (q + 2 : ℝ) * (2 / 4 * ∑ e, c (g e).1 (g e).2) +
          2 * d * top := by ring

#print axioms pair_cost

end
end RailBridge.Uniform

/-!
# A single family of tours from the total cut deficit
-/

namespace RailBridge.Uniform
open Finset Paired
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

open FractionalCuts TSPRealTours

variable [Nontrivial V] {q d : ℕ} {S : Finset E}

/-- The same list pays for all excess repairs on any one prescribed connected set. -/
theorem fixed_deficit_tours {X : Finset E} (o : V) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (he : EvenState g X) (hf : EvenState g (univ \ X))
    (hv : ∀ v, (X ∩ star g v).Nonempty) (hw : ∀ v, ((univ \ X) ∩ star g v).Nonempty)
    (hpack : ∀ Y, (Y = X ∨ Y = univ \ X) → ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧ A.card ≤ (inside g A).card ∧ Disjoint Y (border g A)) →
      2 * q * C.parts.card ≤ 2 * q + d + ∑ A ∈ C.parts, (border g A).card)
    (hs : Connected g S) :
    ∃ l : Fin q × Bool → List V, (∀ a, IsTour o (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ top : ℝ, 0 ≤ top → (∀ e ∈ S, c (g e).1 (g e).2 ≤ top) →
      (∑ a, pathCost c o (l a) o) ≤
        2 * (q + 2 : ℝ) * objective c (graphPoint 4 g) + 2 * d * top := by
  have hall := connected_of_four_cuts hg.cuts
  let R := fun P => q * (repairRank g X P + repairRank g (univ \ X) P)
  have hmod (P Q) : R P + R Q ≤ R (P ∪ Q) + R (P ∩ Q) := by
    dsimp only [R]
    rw [← Nat.mul_add, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have := repairRank_supermodular hall X P Q
    have := repairRank_supermodular hall (univ \ X) P Q
    omega
  have h0 (P : Finset E) (hp : Disjoint P S) : R P ≤ ∑ _e ∈ P, 1 := by
    have hz (Y : Finset E) : repairRank g Y P = 0 := by
      rw [repairRank_eq_zero_iff hall]
      exact connected_mono hs (fun e he => mem_union_right _ (mem_compl.mpr
        (disjoint_right.mp hp he)))
    simp [R,hz]
  have hn : S.Nonempty := by
    obtain ⟨u,v,huv⟩ := exists_pair_ne V
    by_contra h
    have heq := hs (fun x => decide (x = u)) (by simp [not_nonempty_iff_eq_empty.mp h]) u v
    simp [Ne.symm huv] at heq
  have hbudget (P : Finset E) : R P ≤ (∑ _e ∈ P, 1) + d := by
    have h₁ := factor_rank_bound hall he hv hl (hpack _ (.inl rfl)) P
    have h₂ := factor_rank_bound hall hf hw hl (hpack _ (.inr rfl)) P
    have hsplit : (P \ X).card + (P \ (univ \ X)).card = P.card := by
      rw [show P \ (univ \ X) = P ∩ X by ext; simp]
      exact card_sdiff_add_card_inter P X
    rw [Nat.mul_assoc] at h₁ h₂
    simp only [R, Nat.mul_add, sum_const, smul_eq_mul, mul_one]
    omega
  obtain ⟨z,hz,hout,hprice⟩ := extra_capacity R hmod (fun _ => 1) hn h0 hbudget
  apply pair_cost (q := q) o hall he hf S z hz.le hout
  simpa only [sum_const, smul_eq_mul, mul_one] using hprice

#print axioms fixed_deficit_tours

/-- A total deficit bound for cyclic partitions applies to any factor pair. -/
theorem deficit_tours (o : V) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hpack : ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧ A.card ≤ (inside g A).card) →
      (∑ A ∈ C.parts, (2 * q - (border g A).card)) ≤ 2 * q + d) (hs : Connected g S) :
    ∃ l : Fin q × Bool → List V, (∀ a, IsTour o (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ top : ℝ, 0 ≤ top → (∀ e ∈ S, c (g e).1 (g e).2 ≤ top) →
      (∑ a, pathCost c o (l a) o) ≤
        2 * (q + 2 : ℝ) * objective c (graphPoint 4 g) + 2 * d * top := by
  obtain ⟨X,he,hf,hv,hw⟩ := quartic_two_rows hg hl
  apply fixed_deficit_tours (q := q) (d := d) o hg hl he hf hv hw _ hs
  intro _ _ C hc
  exact total_boundary C (hpack C fun A hA => ⟨(hc A hA).1,(hc A hA).2.1⟩)

#print axioms RailBridge.Uniform.deficit_tours

end
end RailBridge.Uniform
