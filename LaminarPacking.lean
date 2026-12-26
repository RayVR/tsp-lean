import CutPacking
import RootedClusters

/-!
# A laminar cut packing on all pairs

At fixed total price, minimize the sum of price times shore size.
The two differences of overlapping incomparable shores preserve the total.
They cannot increase the price on a pair, even if its LP entry is zero.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts CutObjectives
variable {V : Type} [DecidableEq V] {r : V}

private theorem differences (A B : Finset V) (i j : V) :
    delta (A \ B) i j + delta (B \ A) i j ≤ delta A i j + delta B i j := by
  by_cases h : i ∈ A <;> by_cases k : j ∈ A <;>
    by_cases l : i ∈ B <;> by_cases m : j ∈ B <;> norm_num [delta,h,k,l,m]

variable [Fintype V] {c : V → V → ℝ} {B : ℝ}

/-- Replace a packing by a laminar one at the same total price with all pair bounds. -/
theorem laminar_packing {p₀ : Side r → ℝ}
    (hp₀ : ∀ A, 0 ≤ p₀ A) (he : 2 * ∑ A, p₀ A = B)
    (hc : ∀ i j, (∑ A, p₀ A * delta A.val i j) ≤ c i j) :
    ∃ p : Side r → ℝ, (∀ A, 0 ≤ p A) ∧ 2 * ∑ A, p A = B ∧
      (∀ i j, (∑ A, p A * delta A.val i j) ≤ c i j) ∧
      RootedClusters.Laminar ((univ.filter fun A => 0 < p A).image Subtype.val) := by
  let M := ∑ A, p₀ A
  let K : Set (Side r → ℝ) :=
    {p | (∀ A, 0 ≤ p A) ∧ (∑ A, p A) = M ∧ ∀ i j, (∑ A, p A * delta A.val i j) ≤ c i j}
  have hk : IsCompact K := by
    refine (isCompact_Icc (a := (0 : Side r → ℝ)) (b := fun _ => M)).of_isClosed_subset ?_ ?_
    · unfold K
      simp only [Set.setOf_and,Set.setOf_forall]
      refine IsClosed.inter (isClosed_iInter fun A => isClosed_le continuous_const
        (continuous_apply A)) (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_)
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (by fun_prop) continuous_const
    intro p hp
    refine ⟨hp.1,fun A => ?_⟩
    change p A ≤ M
    rw [← hp.2.1]
    exact single_le_sum (fun A _ => hp.1 A) (mem_univ A)
  let price (p : Side r → ℝ) := ∑ A, p A * (A.val.card : ℝ)
  have hh : Continuous price := by unfold price; fun_prop
  obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn ⟨p₀,hp₀,rfl,hc⟩ hh.continuousOn
  refine ⟨p,hp.1,by rw [hp.2.1]; exact he,hp.2.2,?_⟩
  intro S hS T hT
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hT
  by_contra! hbad
  obtain ⟨hs,ht,hd⟩ := hbad
  obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp hd
  have had : A ≠ D := fun h => hs (h ▸ Subset.rfl)
  let U : Side r := ⟨_,sdiff_nonempty.mpr hs,fun h => A.property.2 (mem_sdiff.mp h).1⟩
  let W : Side r := ⟨_,sdiff_nonempty.mpr ht,fun h => D.property.2 (mem_sdiff.mp h).1⟩
  have hua : U.val ⊂ A.val := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hv)).2 hw⟩
  have hwd : W.val ⊂ D.val := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hw)).2 hv⟩
  let a := min (p A) (p D)
  have ha : 0 < a := lt_min (mem_filter.mp hA).2 (mem_filter.mp hD).2
  let q (S : Side r) := p S - (if S = A then a else 0) - (if S = D then a else 0) +
    (if S = U then a else 0) + (if S = W then a else 0)
  have hq (f : Side r → ℝ) :
      (∑ S, q S * f S) = (∑ S, p S * f S) - a * f A - a * f D + a * f U + a * f W := by
    simp only [q,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
      sum_ite_eq',mem_univ,if_true]
  have hmem : q ∈ K := by
    refine ⟨fun S => ?_,?_,fun i j => ?_⟩
    · refine add_nonneg (add_nonneg ?_ (ite_nonneg ha.le le_rfl)) (ite_nonneg ha.le le_rfl)
      by_cases h : S = A
      · simp [h,had,a]
      by_cases h' : S = D
      · simp [h',had.symm,a]
      simpa [h,h'] using hp.1 S
    · have hx := hq (fun _ => 1)
      simp only [mul_one,hp.2.1] at hx
      linarith only [hx]
    rw [hq (fun S => delta S.val i j)]
    have hx : delta U.val i j + delta W.val i j ≤ delta A.val i j + delta D.val i j :=
      differences _ _ _ _
    linarith only [hp.2.2 i j,mul_le_mul_of_nonneg_left hx ha.le]
  have hm : price p ≤ price q := hmin hmem
  have hprice : price q = price p - a * A.val.card - a * D.val.card +
      a * U.val.card + a * W.val.card := hq (fun S => S.val.card)
  have h1 : (U.val.card:ℝ) < A.val.card := by exact_mod_cast card_lt_card hua
  have h2 : (W.val.card:ℝ) < D.val.card := by exact_mod_cast card_lt_card hwd
  linarith only [hm,hprice,mul_lt_mul_of_pos_left h1 ha,mul_lt_mul_of_pos_left h2 ha]

#print axioms laminar_packing

end
end RailBridge.Transport
