import FirstPairs
import ColorTour
import PartitionCharge

/-!
# Partition density from a minimum cut limit

A minimum cut limit gives a maximum value for the number of partition blocks.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq V] [Nonempty V] [DecidableEq E] in
private theorem boundary_eq_card (z : V → Bool) :
    boundary g z = (univ.filter fun e => z (g e).1 ≠ z (g e).2).card := by
  rw [boundary, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : z (g e).1 = z (g e).2 <;> simp [jump, h]

/-- A minimum cut limit gives a maximum value for the partition density. -/
theorem regular_partition_density {k : ℕ} (hk : 0 < k)
    (hc : ∀ z, PathSubtour.Nonconstant z → k ≤ boundary g z)
    (P : Finset E) (f : V → V) (h : ∀ e ∉ P, f (g e).1 = f (g e).2) :
    (((univ.image f).card - 1 : ℕ) : ℝ) ≤
      ∑ _e ∈ P, (1 - 1 / (Fintype.card V : ℝ)) * (2 / (k : ℝ)) := by
  let n := Fintype.card V
  let t := (univ.image f).card
  have hn : 1 ≤ n := Fintype.card_pos
  have hnat : k * n * (t - 1) ≤ 2 * (n - 1) * P.card := by
    by_cases ht : t ≤ 1
    · simp [Nat.sub_eq_zero_of_le ht]
    · have htle : t ≤ n := by
        simpa [t, n] using (card_image_le : (univ.image f).card ≤ (univ : Finset V).card)
      have hpe := partition_edges g f k (fun _ => 0) (fun j hj hother => by
        obtain ⟨v, _, hv⟩ := mem_image.mp hj
        obtain ⟨u, hu⟩ := hother
        let z : V → Bool := fun x => decide (f x = j)
        have hbd := hc z ⟨u, v, by simp [z, hu, hv]⟩
        rw [boundary_eq_card] at hbd
        simpa [z] using hbd) (lt_of_not_ge ht)
      have hcross : (univ.filter fun e => f (g e).1 ≠ f (g e).2).card ≤ P.card :=
        card_le_card fun e he => if hP : e ∈ P then hP else absurd (h e hP) (mem_filter.mp he).2
      simp only [sum_const_zero, add_zero] at hpe
      have hkt : k * t ≤ 2 * P.card := hpe.trans (Nat.mul_le_mul_left 2 hcross)
      have hnt : n * (t - 1) ≤ (n - 1) * t := by
        rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul]
        exact Nat.sub_le_sub_left htle (n * t)
      calc
        k * n * (t - 1) = k * (n * (t - 1)) := by ring
        _ ≤ k * ((n - 1) * t) := Nat.mul_le_mul_left k hnt
        _ = (n - 1) * (k * t) := by ring
        _ ≤ (n - 1) * (2 * P.card) := Nat.mul_le_mul_left (n - 1) hkt
        _ = 2 * (n - 1) * P.card := by ring
  have hreal : (k : ℝ) * (n : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) - 1) * (P.card : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_sub hn] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sum_const, nsmul_eq_mul]
  refine le_of_mul_le_mul_left ?_ (mul_pos hk0 hn0)
  refine hreal.trans_eq ?_
  field_simp
  ring

#print axioms regular_partition_density

end RailBridge

/-!
# Even partitions with a fixed order of pairs

Select one of the colors with equal probability.
The expected number of colors that miss a first pair sets the price of the repairs.
-/

namespace RailBridge
open Finset FractionalCuts TSPRealTours
open scoped Classical

variable {V E Ω D : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] [Fintype Ω] [Fintype D] [Nonempty D]
    {g : E → V × V}

/-- At minimum cut size `2d`, use `d` colors. The mean loss limit is `d / 6` for each pair. -/
theorem first_graph_tours (r : V)
    (hcut : ∀ z, PathSubtour.Nonconstant z → 2 * Fintype.card D ≤ boundary g z)
    (p : Ω → ℝ) (S : Ω × D → Finset E)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hu : ∀ i e, ∃! j, e ∈ S (i,j)) (he : ∀ a, EvenState g (S a))
    (F : Finset (V × V)) (k : V × V → ℕ) (hc : Connected id F)
    (hmiss : ∀ e ∈ F, (∑ a : Ω × D, if FirstMiss g (S a) F k e then p a.1 else 0)
      ≤ (Fintype.card D : ℝ) / 6) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        objective c (graphPoint (2 * Fintype.card D) g) := by
  have hd : 0 < Fintype.card D := Fintype.card_pos
  have hk : 0 < 2 * Fintype.card D := by omega
  have hall : Connected g univ := by
    intro z hz i j
    by_contra hij
    have hzero : boundary g z = 0 := sum_eq_zero fun e _ => by simp [jump, hz e (mem_univ e)]
    exact (lt_of_lt_of_le hk (hcut z ⟨i, j, hij⟩)).ne hzero.symm
  let b := (1 - 1 / (Fintype.card V : ℝ)) / 6
  have hd' : (Fintype.card D : ℝ) ≠ 0 := by positivity
  have hb : PartitionBounds (fun _ => g) S (fun a => p a.1) (fun _ => b) := by
    apply first_partition S (fun a => p a.1) (fun a => hp _) F k hc (by positivity) hmiss
    intro P f hf
    refine (mul_le_mul_of_nonneg_right (regular_partition_density hk hcut P f hf)
      (by positivity : 0 ≤ (Fintype.card D : ℝ) / 6)).trans_eq ?_
    rw [sum_mul]
    refine sum_congr rfl fun e _ => ?_
    dsimp [b]
    push_cast
    field_simp
    ring
  obtain ⟨A, hA, q, l, hq, hq1, hl, hcost⟩ :=
    color_partition_mixture r hall hp hp1 hu he hb
  refine ⟨A, hA, q, l, hq, hq1, hl, ?_⟩
  intro c hs hz hn htri
  refine (hcost c hs hz hn htri).trans_eq ?_
  rw [graphPoint_cost _ _ _ hs, ← mul_sum]
  dsimp [b]
  push_cast
  ring

#print axioms first_graph_tours

end RailBridge
