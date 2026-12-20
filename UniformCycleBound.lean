import BinaryAvoidance
import SmallShoreWidth
import ComponentProbability

/-!
# Global excess bound

Add the component bounds for all proper nonempty sets.
One more term covers the probability that the graph is connected.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [DecidableEq E] in
private lemma mass_le_one {P : Finset E → Prop} (hw : ∀ X, 0 ≤ w X) (hsum : ∑ X, w X = 1) :
    mass w P ≤ 1 := by
  classical
  calc
    mass w P ≤ ∑ X, w X := by
      unfold mass
      refine sum_le_sum fun X _ => ?_
      split_ifs
      · exact le_rfl
      · exact hw X
    _ = 1 := hsum

private lemma sum_card_parts_univ (g : E → V × V) (X : Finset E) :
    ∑ A ∈ (clusters g X univ).parts, A.card = Fintype.card V := by
  simpa using (clusters g X univ).sum_card_parts

private lemma sum_mass_parts (g : E → V × V) (w : Finset E → ℝ) (f : Finset V → ℝ) :
    ∑ A : Finset V, f A * mass w (fun X => A ∈ (clusters g X univ).parts) =
      ∑ X : Finset E, w X * ∑ A ∈ (clusters g X univ).parts, f A := by
  classical
  simp_rw [mass, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  trans ∑ A : Finset V, if A ∈ (clusters g X univ).parts then w X * f A else 0
  · refine sum_congr rfl fun A _ => ?_
    by_cases hA : A ∈ (clusters g X univ).parts <;> simp [hA, mul_comm]
  · rw [sum_ite_mem, univ_inter]

omit [DecidableEq V] in
private lemma sum_singleton_indicator :
    ∑ A : Finset V, (if A.card = 1 then (1 : ℝ) / 45 else 0) = (Fintype.card V : ℝ) / 45 := by
  have hfilter :
      (univ : Finset (Finset V)).filter (fun A => A.card = 1) = powersetCard 1 (univ : Finset V) := by
    ext A
    simp [mem_powersetCard]
  rw [← sum_filter, hfilter, sum_const, card_powersetCard, card_univ, Nat.choose_one_right,
    nsmul_eq_mul]
  ring

private lemma excess_eq_sum_mass (g : E → V × V) (w : Finset E → ℝ) (hsum : ∑ X, w X = 1) :
    excess g w univ =
      (∑ A : Finset V, (1 - (A.card : ℝ) / 9) * mass w (fun X => A ∈ (clusters g X univ).parts)) +
        (Fintype.card V : ℝ) / 9 - 1 := by
  rw [sum_mass_parts]
  have hinner :
      ∀ X : Finset E,
        ∑ A ∈ (clusters g X univ).parts, (1 - (A.card : ℝ) / 9) =
          ((clusters g X univ).parts.card : ℝ) - (Fintype.card V : ℝ) / 9 := by
    intro X
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div]
    have hcard :
        ∑ A ∈ (clusters g X univ).parts, (A.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast sum_card_parts_univ g X
    rw [hcard]
  simp_rw [hinner]
  unfold excess
  have hsplit :
      ∑ X : Finset E, w X * (((clusters g X univ).parts.card : ℝ) - 1) =
        (∑ X : Finset E, w X * (((clusters g X univ).parts.card : ℝ) - (Fintype.card V : ℝ) / 9)) +
          (∑ X : Finset E, w X) * ((Fintype.card V : ℝ) / 9 - 1) := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    ring
  rw [hsplit, hsum]
  ring

private lemma proper_term_le (g : E → V × V) (w q : Finset E → ℝ)
    (hw : ∀ X, 0 ≤ w X) (hq : ∀ X, 0 ≤ q X)
    (hsmall : ∀ A : Finset V, A.Nonempty → A ≠ univ → A.card ≤ 8 →
      (1 - (A.card : ℝ) / 9) * mass w (fun X => A ∈ (clusters g X univ).parts) ≤
        (A.card : ℝ) / 30 * mass q (fun X => A ∈ (clusters g X univ).parts) +
        (if A.card = 1 then (1:ℝ)/45 else 0))
    {A : Finset V} (hA : A ≠ univ) :
    (1 - (A.card : ℝ) / 9) * mass w (fun X => A ∈ (clusters g X univ).parts) ≤
      (A.card : ℝ) / 30 * mass q (fun X => A ∈ (clusters g X univ).parts) +
      (if A.card = 1 then (1 : ℝ) / 45 else 0) := by
  have hrhs_nonneg :
      0 ≤ (A.card : ℝ) / 30 * mass q (fun X => A ∈ (clusters g X univ).parts) +
        (if A.card = 1 then (1 : ℝ) / 45 else 0) := by
    have hqmass : 0 ≤ mass q (fun X => A ∈ (clusters g X univ).parts) := mass_nonneg hq _
    have h1 : 0 ≤ (A.card : ℝ) / 30 * mass q (fun X => A ∈ (clusters g X univ).parts) :=
      mul_nonneg (by positivity) hqmass
    have h2 : 0 ≤ (if A.card = 1 then (1 : ℝ) / 45 else 0) := by
      split_ifs <;> norm_num
    linarith
  by_cases hne : A.Nonempty
  · by_cases hcard : A.card ≤ 8
    · exact hsmall A hne hA hcard
    · have hge9 : (9 : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast (show 9 ≤ A.card by omega)
      have hcoeff : 1 - (A.card : ℝ) / 9 ≤ 0 := by linarith
      have hwmass : 0 ≤ mass w (fun X => A ∈ (clusters g X univ).parts) := mass_nonneg hw _
      have hlhs : (1 - (A.card : ℝ) / 9) * mass w (fun X => A ∈ (clusters g X univ).parts) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoeff hwmass
      linarith
  · have hAempty : A = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hzero : mass w (fun X => A ∈ (clusters g X univ).parts) = 0 := by
      classical
      unfold mass
      refine sum_eq_zero fun X _ => ?_
      rw [if_neg]
      rw [hAempty]
      exact (clusters g X univ).not_bot_mem
    rw [hzero, mul_zero]
    exact hrhs_nonneg

private lemma univ_term_le (g : E → V × V) (w : Finset E → ℝ)
    (hw : ∀ X, 0 ≤ w X) (hsum : ∑ X, w X = 1) (h2 : 2 ≤ Fintype.card V) :
    (1 - (Fintype.card V : ℝ) / 9) * mass w (fun X => univ ∈ (clusters g X univ).parts) ≤
      (5 : ℝ) / 6 := by
  have hm0 : 0 ≤ mass w (fun X => univ ∈ (clusters g X univ).parts) := mass_nonneg hw _
  have hm1 : mass w (fun X => univ ∈ (clusters g X univ).parts) ≤ 1 := mass_le_one hw hsum
  have h2r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2
  by_cases h9 : (Fintype.card V : ℝ) ≤ 9
  · have hcoeff : 0 ≤ 1 - (Fintype.card V : ℝ) / 9 := by linarith
    have hmul :
        (1 - (Fintype.card V : ℝ) / 9) * mass w (fun X => univ ∈ (clusters g X univ).parts) ≤
          1 - (Fintype.card V : ℝ) / 9 := by
      nlinarith
    linarith
  · have hcoeff : 1 - (Fintype.card V : ℝ) / 9 ≤ 0 := by linarith
    have hmul :
        (1 - (Fintype.card V : ℝ) / 9) * mass w (fun X => univ ∈ (clusters g X univ).parts) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff hm0
    linarith

private lemma excess_le_zero_of_card_one (g : E → V × V) (w : Finset E → ℝ)
    (hw : ∀ X, 0 ≤ w X) (h1 : Fintype.card V = 1) :
    excess g w univ ≤ 0 := by
  unfold excess
  refine sum_nonpos fun X _ => ?_
  have hparts_le : (clusters g X univ).parts.card ≤ 1 := by
    calc
      (clusters g X univ).parts.card = ∑ _A ∈ (clusters g X univ).parts, 1 := by simp
      _ ≤ ∑ A ∈ (clusters g X univ).parts, A.card := by
        refine sum_le_sum fun A hA => ?_
        have hne : A ≠ ∅ := fun h => by
          rw [h] at hA
          exact (clusters g X univ).not_bot_mem hA
        exact Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hne))
      _ = Fintype.card V := sum_card_parts_univ g X
      _ = 1 := h1
  have hsub : ((clusters g X univ).parts.card : ℝ) - 1 ≤ 0 := by
    have : ((clusters g X univ).parts.card : ℝ) ≤ 1 := by exact_mod_cast hparts_le
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (hw X) hsub

theorem excess_global [Nonempty V] (hw : VoidLaw g w)
    (q : Finset E → ℝ) (hq : ∀ X, 0 ≤ q X) (hqsum : ∑ X, q X = 1)
    (hsmall : ∀ A : Finset V, A.Nonempty → A ≠ univ → A.card ≤ 8 →
      (1 - (A.card : ℝ) / 9) * mass w (fun X => A ∈ (clusters g X univ).parts) ≤
        (A.card : ℝ) / 30 * mass q (fun X => A ∈ (clusters g X univ).parts) +
        (if A.card = 1 then (1:ℝ)/45 else 0)) :
    excess g w univ ≤ ((Fintype.card V : ℝ) - 1) / 6 := by
  by_cases h2 : 2 ≤ Fintype.card V
  · rw [excess_eq_sum_mass g w hw.2.1]
    rw [← add_sum_erase _ _ (mem_univ (univ : Finset V))]
    have huniv :
        (1 - ((univ : Finset V).card : ℝ) / 9) *
          mass w (fun X => univ ∈ (clusters g X univ).parts) ≤ (5 : ℝ) / 6 := by
      simpa [card_univ] using univ_term_le g w hw.1 hw.2.1 h2
    have hproper :
        ∑ A ∈ (univ : Finset (Finset V)).erase univ,
          (1 - (A.card : ℝ) / 9) * mass w (fun X => A ∈ (clusters g X univ).parts) ≤
        ∑ A ∈ (univ : Finset (Finset V)).erase univ,
          ((A.card : ℝ) / 30 * mass q (fun X => A ∈ (clusters g X univ).parts) +
            (if A.card = 1 then (1 : ℝ) / 45 else 0)) := by
      refine sum_le_sum fun A hA => ?_
      exact proper_term_le g w q hw.1 hq hsmall (ne_of_mem_erase hA)
    have hqpart :
        ∑ A ∈ (univ : Finset (Finset V)).erase univ,
          (A.card : ℝ) / 30 * mass q (fun X => A ∈ (clusters g X univ).parts) ≤
        (Fintype.card V : ℝ) / 30 := by
      calc
        ∑ A ∈ (univ : Finset (Finset V)).erase univ,
            (A.card : ℝ) / 30 * mass q (fun X => A ∈ (clusters g X univ).parts) ≤
          ∑ A : Finset V,
            (A.card : ℝ) / 30 * mass q (fun X => A ∈ (clusters g X univ).parts) := by
          refine sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun A _ _ => ?_
          exact mul_nonneg (by positivity) (mass_nonneg hq _)
        _ = ∑ X : Finset E, q X * ∑ A ∈ (clusters g X univ).parts, (A.card : ℝ) / 30 :=
          sum_mass_parts g q (fun A => (A.card : ℝ) / 30)
        _ = ∑ X : Finset E, q X * ((Fintype.card V : ℝ) / 30) := by
          refine sum_congr rfl fun X _ => ?_
          rw [← sum_div]
          have hcard :
              ∑ A ∈ (clusters g X univ).parts, (A.card : ℝ) = (Fintype.card V : ℝ) := by
            exact_mod_cast sum_card_parts_univ g X
          rw [hcard]
        _ = (∑ X : Finset E, q X) * ((Fintype.card V : ℝ) / 30) := (sum_mul ..).symm
        _ = (Fintype.card V : ℝ) / 30 := by rw [hqsum, one_mul]
    have hsing :
        ∑ A ∈ (univ : Finset (Finset V)).erase univ,
          (if A.card = 1 then (1 : ℝ) / 45 else 0) ≤ (Fintype.card V : ℝ) / 45 := by
      calc
        ∑ A ∈ (univ : Finset (Finset V)).erase univ,
            (if A.card = 1 then (1 : ℝ) / 45 else 0) ≤
          ∑ A : Finset V, (if A.card = 1 then (1 : ℝ) / 45 else 0) := by
          refine sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun A _ _ => ?_
          split_ifs <;> norm_num
        _ = (Fintype.card V : ℝ) / 45 := sum_singleton_indicator
    rw [sum_add_distrib] at hproper
    linarith
  · have h1 : Fintype.card V = 1 := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      omega
    have hle : excess g w univ ≤ 0 := excess_le_zero_of_card_one g w hw.1 h1
    rw [h1]
    norm_num
    exact hle

#print axioms excess_global

end
end RailBridge.Uniform

/-!
# The mean number of components of a uniform binary flow

The comparison with independent edges only requires the probabilities of empty edge sets.
The graph can have loops and parallel edges.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private theorem proper_component (hw : VoidLaw g w) (hg : Wide g) (hr : Reduced g w)
    (U : Finset V) (hn : U.Nonempty) (hu : U ≠ univ) (hk : U.card ≤ 8) :
    (1 - (U.card : ℝ) / 9) * mass w (fun X => U ∈ (clusters g X univ).parts) ≤
      (U.card : ℝ) / 30 * mass (draw (10/13)) (fun X => U ∈ (clusters g X univ).parts) +
      (if U.card = 1 then (1:ℝ)/45 else 0) := by
  split
  next h => exact one_component hw hg hn hu h
  next h =>
    rw [add_zero]
    have hk2 : 2 ≤ U.card := by have := card_pos.mpr hn; omega
    have hy := mass_nonneg (E := E) (draw_nonneg (q := 10/13) (by norm_num) (by norm_num))
      (fun X => U ∈ (clusters g X univ).parts)
    by_cases hj : Joins g univ U
    · obtain ⟨A,ha,hs,hmin⟩ := minimum_internal g hk2
      let m := min 6 (across g U A).card
      have hx := cycle_cluster_bound hw hg hn hu hj ha hs
      by_cases hm : 2 ≤ m
      · have h2 : U.card = 2 → m = 2 := by
          intro he
          have hcap := parallel_cap hw hg hr he ha hs
          unfold m at *
          omega
        exact rate_cast hk2 hk (reduced_width hw hg hr U hn hu hk) (hg U hn hu).2
          hm (min_le_left _ _) h2 hx
          (draw_cluster_bound (reduced_width hw hg hr) hg hn hu hk hm
            (fun B hb hB => (min_le_right _ _).trans (hmin B hb hB)))
      · have hlow : m ≠ 6 := by omega
        have hz : m - 1 = 0 := by omega
        change mass w _ ≤ (if m = 6 then 1 else 1 - (1:ℝ) / 2^(m-1)) * _ at hx
        rw [if_neg hlow, hz, pow_zero, div_one, sub_self, zero_mul] at hx
        have hu8 : (U.card : ℝ) ≤ 8 := by exact_mod_cast hk
        exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hx).trans (by positivity)
    rw [absent_part w (fun h => hj h.2), mul_zero]
    positivity

theorem wide_excess [Nonempty V] (hg : Wide g) (hw : VoidLaw g w) :
    excess g w univ ≤ ((Fintype.card V : ℝ) - 1) / 6 := by
  apply six_reduce _ hg hw
  intro W _ _ _ G hG hW hR
  exact excess_global hW (draw (10/13)) (draw_nonneg (by norm_num) (by norm_num))
    (draw_sum _) (proper_component hW hG hR)

theorem wide_joins (hg : Wide g) : Joins g univ univ := by
  rw [joins_iff_cut]
  intro A hn hs ha
  rw [across_full] at ha
  have hz : border g A = ∅ := eq_empty_iff_forall_not_mem.mpr fun _ h =>
    disjoint_left.mp ha (mem_univ _) h
  have h6 := (hg A hn (ne_of_ssubset hs)).1
  simp [hz] at h6

/-- For minimum cut six or more, the mean number of components is at most `1 + (n - 1) / 6`. -/
theorem uniform_bound [Nonempty V] (hg : Wide g) :
    (∑ x ∈ allCycles g, (((clusters g (selected x) univ).parts.card : ℝ) - 1)) /
        ((allCycles g).card : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / 6 := by
  rw [← cycle_average]
  exact wide_excess hg (cycle_law (wide_joins hg))


end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.uniform_bound
