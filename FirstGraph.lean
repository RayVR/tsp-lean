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

omit [Nonempty V] in
/-- Count each edge of the partition at its two ends. -/
theorem count_crossing_edges {k : ℕ}
    (hc : ∀ z, PathSubtour.Nonconstant z → k ≤ boundary g z)
    (P : Finset E) (f : V → V) (h : ∀ e ∉ P, f (g e).1 = f (g e).2)
    (ht : 1 < (univ.image f).card) :
    k * (univ.image f).card ≤ 2 * P.card := by
  have hpe := partition_edges g f k (fun _ => 0) (fun j hj hother => by
    obtain ⟨v, _, hv⟩ := mem_image.mp hj
    obtain ⟨u, hu⟩ := hother
    let z : V → Bool := fun x => decide (f x = j)
    have hbd := hc z ⟨u, v, by simp [z, hu, hv]⟩
    rw [boundary_eq_card] at hbd
    simpa [z] using hbd) ht
  have hcross : (univ.filter fun e => f (g e).1 ≠ f (g e).2).card ≤ P.card :=
    card_le_card fun e he => if hP : e ∈ P then hP else absurd (h e hP) (mem_filter.mp he).2
  simp only [sum_const_zero, add_zero] at hpe
  exact hpe.trans (Nat.mul_le_mul_left 2 hcross)

#print axioms count_crossing_edges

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
      have hkt : k * t ≤ 2 * P.card :=
        count_crossing_edges hc P f h (lt_of_not_ge ht)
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
# Tour bounds for even partitions

Select one of the colors with equal probability.
The rank bound sets the price of the repairs.
-/

namespace RailBridge
open Finset FractionalCuts TSPRealTours
open scoped Classical

variable {V E Ω D : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] [Fintype Ω] [Fintype D] [Nonempty D]
    {g : E → V × V}

/-- At minimum cut size `2d`, use `d` colors. The rank limit is `d / 6`. -/
theorem rank_graph_tours (r : V)
    (hcut : ∀ z, PathSubtour.Nonconstant z → 2 * Fintype.card D ≤ boundary g z)
    (p : Ω → ℝ) (S : Ω × D → Finset E)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hu : ∀ i e, ∃! j, e ∈ S (i,j)) (he : ∀ a, EvenState g (S a))
    (hr : RankBound g S (fun a => p a.1) ((Fintype.card D : ℝ) / 6)) :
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
    apply hr.partition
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

#print axioms rank_graph_tours

end RailBridge

/-!
# A minimum cut of 4 from a rank limit

A rank limit of `1 / 3` on pairs of `EvenState` sets gives a minimum cut of 4.
-/

namespace RailBridge
open Finset

private theorem even_cross {V E : Type} {g : E → V × V} {s : Finset E}
    (he : EvenState g s) (z : V → Bool) :
    Even (∑ e ∈ s, jump (z (g e).1) (z (g e).2)) := by
  have hj (x y : Bool) : (jump x y : ZMod 2) =
      (if x then 1 else 0) + (if y then 1 else 0) := by
    cases x <;> cases y <;> decide
  apply ZMod.eq_zero_iff_even.mp
  simpa only [Nat.cast_sum, hj] using he (fun v => if z v then 1 else 0)

private theorem pair_cross_sum {V E : Type} [Fintype E] (g : E → V × V)
    {s : Bool → Finset E} (hu : ∀ e, ∃! b, e ∈ s b) (z : V → Bool) :
    (∑ e ∈ s true, jump (z (g e).1) (z (g e).2)) +
      (∑ e ∈ s false, jump (z (g e).1) (z (g e).2)) = boundary g z := by
  have hd : Disjoint (s true) (s false) := by
    rw [disjoint_left]
    intro e ht hf
    exact Bool.noConfusion ((hu e).unique ht hf)
  have hu' : (s true).disjUnion (s false) hd = univ := by
    ext e
    simp only [mem_disjUnion, mem_univ, iff_true]
    obtain ⟨b, hb, _⟩ := hu e
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  rw [← sum_disjUnion hd, hu']
  rfl

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    {g : E → V × V} {S : I × Bool → Finset E} {p : I → ℝ}

/-- A rank limit of `1 / 3` on pairs of `EvenState` sets gives `4 ≤ boundary g z`. -/
theorem four_cut_of_rank (hp : ∑ i, p i = 1)
    (hu : ∀ i e, ∃! b, e ∈ S (i,b)) (he : ∀ a, EvenState g (S a))
    (hr : RankBound g S (fun i => p i.1) (1/3))
    (z : V → Bool) (hz : PathSubtour.Nonconstant z) : 4 ≤ boundary g z := by
  by_contra hlt
  let c (a : I × Bool) : ℕ := ∑ e ∈ S a, jump (z (g e).1) (z (g e).2)
  let b : I → Bool := fun i => decide (c (i, true) = 0)
  have hb (i : I) : c (i, b i) = 0 := by
    by_cases h0 : c (i, true) = 0
    · simp [b, h0]
    · simp only [b, h0, decide_false]
      obtain ⟨k₁, hk₁⟩ := even_cross (he (i, true)) z
      obtain ⟨k₂, hk₂⟩ := even_cross (he (i, false)) z
      have hsum := pair_cross_sum g (hu i) z
      dsimp only [c] at h0 ⊢
      omega
  have hconst (i : I) (e : E) (hmem : e ∈ S (i, b i)) : z (g e).1 = z (g e).2 := by
    simpa [jump] using (sum_eq_zero_iff.mp (hb i)) e hmem
  let f : I × Bool → V → Bool := fun a v => if a.2 = b a.1 then z v else false
  have hbd := hr z f
    (fun ⟨i, d⟩ e hmem => by
      dsimp only [f]
      split_ifs with h
      · exact hconst i e (h ▸ hmem)
      · rfl)
    (fun a u v huv => by simp [f, huv])
  obtain ⟨u, v, huv⟩ := hz
  have hz_card : (univ.image z).card = 2 := by
    have himg : univ.image z = univ := by
      ext x
      simp only [mem_image, mem_univ, true_and, iff_true]
      by_cases hx : z u = x
      · exact ⟨u, hx⟩
      · refine ⟨v, ?_⟩
        cases hzu : z u <;> cases hzv : z v <;> cases x <;> simp_all
    rw [himg]
    rfl
  have hfalse_card : (univ.image (fun _ : V => false)).card = 1 := by
    rw [image_const ⟨u, mem_univ u⟩, card_singleton]
  have hlhs : (∑ a : I × Bool, p a.1 * (((univ.image (f a)).card - 1 : ℕ) : ℝ)) = 1 := by
    rw [Fintype.sum_prod_type, ← hp]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    cases hbi : b i <;> simp [f, hbi, hz_card, hfalse_card]
  rw [hlhs, hz_card] at hbd
  norm_num at hbd

#print axioms four_cut_of_rank

end RailBridge
