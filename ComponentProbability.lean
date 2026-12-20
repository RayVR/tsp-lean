import RateComparison
import PercolationBound
import InternalAvoidance

/-!
# Single-vertex component bound

An isolated vertex has no active edge to a different vertex.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] in
private lemma joins_of_card_one (hk : U.card = 1) (X : Finset E) : Joins g X U := by
  intro v hv u hu
  rw [card_le_one.mp hk.le v hv u hu]

theorem border_avoid (hw : VoidLaw g w) (hg : Wide g) (hn : U.Nonempty) (hu : U ≠ univ)
    (hj : Joins g univ U) :
    mass w (fun X => Disjoint X (border g U)) ≤
      2 ^ ((border g U).card / 6) / 2 ^ (border g U).card := by
  rw [hw.2.2 (border g U) (fun _ h => border_off h)]
  have hcap : (2 : ℝ) ^ (clusters g (univ \ border g U) univ).parts.card ≤
      2 ^ (1 + (border g U).card / 6) :=
    pow_le_pow_right₀ (by norm_num) (border_cap hg hn hu hj)
  calc
    (2 : ℝ) ^ (clusters g (univ \ border g U) univ).parts.card / 2 ^ ((border g U).card + 1)
      ≤ 2 ^ (1 + (border g U).card / 6) / 2 ^ ((border g U).card + 1) :=
        div_le_div_of_nonneg_right hcap (by positivity)
    _ = 2 ^ ((border g U).card / 6) / 2 ^ (border g U).card := by
        rw [pow_add, pow_one, pow_succ', mul_div_mul_left _ _ (by norm_num)]

theorem one_component (hw : VoidLaw g w) (hg : Wide g) (hn : U.Nonempty)
    (hu : U ≠ univ) (hk : U.card = 1) :
    (1 - (U.card : ℝ) / 9) * mass w (fun X => U ∈ (clusters g X univ).parts) ≤
        (U.card : ℝ) / 30 * mass (draw (10/13)) (fun X => U ∈ (clusters g X univ).parts) +
        1 / 45 := by
  have hev : (fun X : Finset E => U ∈ (clusters g X univ).parts) =
      (fun X : Finset E => Disjoint X (border g U)) := by
    funext X
    exact propext (by
      rw [mem_clusters, across_full]
      exact ⟨fun h => h.2.2.2, fun h => ⟨hn, subset_univ U, joins_of_card_one hk X, h⟩⟩)
  have hdraw : mass (draw (10 / 13)) (fun X : Finset E => Disjoint X (border g U)) =
      (10 / 13 : ℝ) ^ (border g U).card := by
    have hoff := draw_off (E := E) (10 / 13) (fun _ => True) (border g U) (fun _ _ _ => Iff.rfl)
    have htrue : mass (draw (10 / 13)) (fun _ : Finset E => True) = 1 := by
      simp [mass, draw_sum]
    simpa [htrue] using hoff
  have havoid := border_avoid hw hg hn hu (joins_of_card_one hk univ)
  have hrate := singleton_rate (hg U hn hu).1
  rw [hev, hdraw, hk]
  push_cast
  calc
    (1 - (1 : ℝ) / 9) * mass w (fun X => Disjoint X (border g U))
      ≤ (1 - (1 : ℝ) / 9) * (2 ^ ((border g U).card / 6) / 2 ^ (border g U).card) :=
        mul_le_mul_of_nonneg_left havoid (by norm_num)
    _ ≤ (1 : ℝ) / 30 * (10 / 13 : ℝ) ^ (border g U).card + 1 / 45 := hrate

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.border_avoid
#print axioms RailBridge.Uniform.one_component

/-!
# Comparison of the two component probabilities

An internal cut of size one makes the first probability zero.
The estimate uses the minimum of six and the internal cut size.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

theorem cycle_cluster_bound (hw : VoidLaw g w) (hg : Wide g) (hn : U.Nonempty)
    (hu : U ≠ univ) (hj : Joins g univ U)
    (ha : A.Nonempty) (hs : A ⊂ U) :
    mass w (fun X => U ∈ (clusters g X univ).parts) ≤
      (if min 6 (across g U A).card = 6 then 1 else
        1 - (1:ℝ) / 2^(min 6 (across g U A).card - 1)) *
        (2^((border g U).card / 6) / 2^(border g U).card) := by
  have h₁ : ∀ X, U ∈ (clusters g X univ).parts → Disjoint X (border g U) := by
    intro X hx
    simpa only [across_full] using (mem_clusters.mp hx).2.2.2
  have h₂ := border_avoid hw hg hn hu hj
  split
  · rw [one_mul]
    exact (mass_le hw.1 h₁).trans h₂
  next h =>
    rw [min_eq_right (by omega : (across g U A).card ≤ 6)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ ?_)
    · refine avoid_loss (M := across g U A) hw (fun _ h => border_off h)
        (fun _ h => border_off (mem_inter.mp h).2) ?_ ?_
      · have hc := internal_gain hj ha hs
        omega
      exact fun X hx => ⟨h₁ X hx, joins_iff_cut.mp (mem_clusters.mp hx).2.2.1 A ha hs⟩
    · exact sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem draw_cluster_bound {m : ℕ}
    (hp : ∀ A : Finset V, A.Nonempty → A ≠ univ →
        A.card ≤ 8 → width A.card ≤ (border g A).card)
    (hg : Wide g) (hn : U.Nonempty) (hu : U ≠ univ) (hk : U.card ≤ 8)
    (hm : 2 ≤ m) (hmin : ∀ A, A.Nonempty → A ⊂ U → m ≤ (across g U A).card) :
    (10/13:ℝ)^(border g U).card * curve (rates U.card (border g U).card m) (10/13) ≤
      mass (draw (10/13)) (fun X => U ∈ (clusters g X univ).parts) := by
  rw [independent_cluster hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine pivotal_compare (card_pos.mpr hn) hm (fun X => (clusters g X U).parts.card)
    (fun _ _ h => clusters_mono h) ?_ ?_ _ (by norm_num) (by norm_num)
  · exact fun X => (clusters g X U).card_parts_le_card
  · exact fun _ hi _ _ hx => cluster_pivots hp hg hu hk hmin hi hx


end
end RailBridge.Uniform
