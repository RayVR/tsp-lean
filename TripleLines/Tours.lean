import TripleLines.Rows
import TripleLines.Root
import TripleLines.Splice
import EulerBasis
import RepairTours
import RegularGraphPoint

/-!
# Tours from six factors with four spare edges

Use each factor twice to avoid repairs on four prescribed
edges. Use each factor once per vertex for a strict ratio
that applies to all symmetric metrics.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {p : Fin 3 → E → Bool}

theorem SixRows.rank [Nonempty V] (ht : SixRows g p) (P : Finset E) :
    let X := fun i : Fin 3 × Bool => color (p i.1) i.2
    (∑ i, repairRank g (X i) P) = 0 ∨ 2 * (∑ i, repairRank g (X i) P) + 4 ≤ P.card := by
  intro X
  choose f hf hd using fun i => repair_rank_labels (connected_of_four_cuts ht.cuts) (X i) P
  simpa only [deficit,hd] using ht.budget P f hf

open TSPRealTours FractionalCuts

variable [Nontrivial V]

theorem paired_tours (hall : Connected g univ) (heven : ∀ j b, EvenState g (color (p j) b))
    (r : V) (q : ℕ) (z : E → ℕ) (hz : ∀ P : Finset E,
      q * (∑ i : Fin 3 × Bool, repairRank g (color (p i.1) i.2) P) ≤ ∑ e ∈ P, z e) :
    ∃ l : Fin q × Fin 3 × Bool → List V, (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) ≤ ∑ e, ((3 * q + 2 * z e : ℕ) : ℝ) * c (g e).1 (g e).2 := by
  let X (i : Fin 3 × Bool) := color (p i.1) i.2
  let R (i : Fin q × Fin 3 × Bool) := X i.2
  let b (e) := 3 * q + 2 * z e
  have hc (e) : copies R e = 3 * q := by
    have h (j : Fin 3) : (∑ d : Bool, if e ∈ X (j,d) then 1 else 0 : ℕ) = 1 := by
      rw [Fintype.sum_bool]
      cases he : p j e <;> simp [X,color,he]
    rw [copies,Fintype.sum_prod_type]
    simp_rw [R,Fintype.sum_prod_type,h]
    simp [mul_comm]
  refine repair_tours (S := R) (b := b) r hall
    (fun i => heven i.2.1 i.2.2) (fun e => by rw [hc]; exact Nat.le_add_right _ _) ?_
  intro P
  have he (e) : (b e - copies R e) / 2 = z e := by
    rw [hc]
    unfold b
    omega
  rw [Fintype.sum_prod_type]
  simp only [he,R,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact hz P

theorem SixRows.tours (ht : SixRows g p) (r : V)
    (q : ℕ) (z : E → ℕ) (hz : ∀ P : Finset E, q * P.card ≤ 2 * (∑ e ∈ P, z e) + 4 * q) :
    ∃ l : Fin q × Fin 3 × Bool → List V, (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) ≤ ∑ e, ((3 * q + 2 * z e : ℕ) : ℝ) * c (g e).1 (g e).2 := by
  let X (i : Fin 3 × Bool) := color (p i.1) i.2
  refine paired_tours (connected_of_four_cuts ht.cuts) ht.even r q z ?_
  intro P
  change q * (∑ i, repairRank g (X i) P) ≤ _
  rcases ht.rank P with h|h
  · change (∑ i, repairRank g (X i) P) = 0 at h
    simp [h]
  have h' := (Nat.mul_le_mul_left q h).trans (hz P)
  change q * (2 * (∑ i, repairRank g (X i) P) + 4) ≤ _ at h'
  rw [mul_add,mul_left_comm q 2,mul_comm q 4] at h'
  omega

#print axioms SixRows.tours

/-- An unused repair edge saves one sixth of its metric cost.
The result permits any set of such edges. -/
theorem twelve_saved (hall : Connected g univ) (heven : ∀ j b, EvenState g (color (p j) b))
    (r : V) (Z : Finset E) (hz : ∀ P : Finset E,
      2 * (∑ i : Fin 3 × Bool, repairRank g (color (p i.1) i.2) P) ≤ (P \ Z).card) :
    ∃ l : Fin 2 × Fin 3 × Bool → List V, (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) / 12 ≤
        4 / 3 * objective c (graphPoint 4 g) - (∑ e ∈ Z, c (g e).1 (g e).2) / 6 := by
  let z (e) := if e ∈ Z then 0 else 1
  obtain ⟨l,hl,hc⟩ := paired_tours hall heven r 2 z (by
    intro P
    simpa [sdiff_eq_filter,card_filter,z] using hz P)
  refine ⟨l,hl,fun c cs cz cn ct => ?_⟩
  have hs := hc c cs cz cn ct
  let w (e : E) := c (g e).1 (g e).2
  have he (e : E) : ((3 * 2 + 2 * z e : ℕ) : ℝ) * c (g e).1 (g e).2 =
      8 * w e - 2 * (if e ∈ Z then w e else 0) := by
    by_cases h : e ∈ Z <;> simp [z,w,h]
    ring
  simp_rw [he] at hs
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter] at hs
  rw [graphPoint_cost _ _ _ cs]
  unfold w at hs
  push_cast
  linarith only [hs]

#print axioms twelve_saved

theorem SixRows.twelve (ht : SixRows g p) (r : V)
    (Z : Finset E) (hz : Z.card ≤ 4) :
    ∃ l : Fin 2 × Fin 3 × Bool → List V, (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) / 12 ≤
        4 / 3 * objective c (graphPoint 4 g) - (∑ e ∈ Z, c (g e).1 (g e).2) / 6 := by
  refine twelve_saved (connected_of_four_cuts ht.cuts) ht.even r Z fun P => ?_
  have := card_sdiff_add_card_inter P Z
  have := card_le_card (show P ∩ Z ⊆ Z from inter_subset_right)
  have h : (∑ i : Fin 3 × Bool, repairRank g (color (p i.1) i.2) P) = 0 ∨
      2 * (∑ i : Fin 3 × Bool, repairRank g (color (p i.1) i.2) P) + 4 ≤ P.card := ht.rank P
  omega

theorem SixRows.strict (ht : SixRows g p) (heven : Even (Fintype.card V))
    (hsize : Fintype.card E ≤ 2 * Fintype.card V) (r : V) :
    ∃ l : Fin (Fintype.card V) × Fin 3 × Bool → List V, (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) / (6 * (Fintype.card V : ℝ)) ≤
        (4 / 3 - 2 / (3 * (Fintype.card V : ℝ))) * objective c (graphPoint 4 g) := by
  let n := Fintype.card V
  let z := (n - 2) / 2
  have hn : 1 < n := Fintype.one_lt_card
  have hz : 2 * z + 2 = n := by
    have hd : 2 ∣ n := even_iff_two_dvd.mp heven
    unfold z
    omega
  have h (P : Finset E) : n * P.card ≤ 2 * (∑ _ ∈ P, z) + 4 * n := by
    have hcard : P.card ≤ 2 * n := (card_le_univ P).trans hsize
    rw [sum_const,smul_eq_mul,mul_comm P.card,← mul_assoc]
    have he := congrArg (fun a => a * P.card) hz
    simp only [add_mul] at he
    omega
  obtain ⟨l,hl,hc⟩ := ht.tours r n (fun _ => z) h
  refine ⟨l,hl,fun c cs cz cn ct => ?_⟩
  have hs := hc c cs cz cn ct
  rw [← mul_sum] at hs
  rw [graphPoint_cost _ _ _ cs]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : ((3 * n + 2 * z : ℕ) : ℝ) = 4 * n - 2 := by
    have hz' : (2:ℝ) * z + 2 = n := by exact_mod_cast hz
    push_cast
    linarith only [hz']
  rw [he] at hs
  change _ / (6 * (n : ℝ)) ≤ (4 / 3 - 2 / (3 * (n : ℝ))) * _
  refine (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * n)).mpr (hs.trans_eq ?_)
  push_cast
  field_simp
  ring

theorem Reserve.twelve (ht : Reserve g k) (hg : Quartic g) (hp : Proper g k) (r : V)
    (Z : Finset E) (hz : Z.card ≤ 4) :
    ∃ l : Fin 2 × Fin 3 × Bool → List V, (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) / 12 ≤
        4 / 3 * objective c (graphPoint 4 g) - (∑ e ∈ Z, c (g e).1 (g e).2) / 6 :=
  (ht.rows hg hp).twelve r Z hz

theorem Reserve.strict (ht : Reserve g k) (hg : Quartic g) (hp : Proper g k)
    (hloop : ∀ e, (g e).1 ≠ (g e).2) (r : V) :
    ∃ l : Fin (Fintype.card V) × Fin 3 × Bool → List V, (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) / (6 * (Fintype.card V : ℝ)) ≤
        (4 / 3 - 2 / (3 * (Fintype.card V : ℝ))) * objective c (graphPoint 4 g) := by
  apply (ht.rows hg hp).strict _ (Turns.four_count hg hloop).le r
  have hall := hp.even 0 (fun _ => 1) (by intro _ _; rfl)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hall
  exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hall)

#print axioms SixRows.twelve
#print axioms SixRows.strict
#print axioms Reserve.twelve
#print axioms Reserve.strict

end
end RailBridge.PairRank
