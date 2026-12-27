import Rungs.Cover

/-!
# Remove matched rail pairs and keep a connection
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}

theorem omit_matches (hg : Core g) (v : V) (M : Finset E)
    (w : E → ℝ) {p : ℝ} (h : Cover g p) :
    ∃ O ⊆ M, Connected g Oᶜ ∧ p * (∑ e ∈ M, w e) ≤ ∑ e ∈ O, w e := by
  letI : Nonempty V := ⟨v⟩
  let u (e : E) := if e ∈ M ∧ 0 ≤ w e then w e else 0
  have hu (e) : 0 ≤ u e := by unfold u; split <;> simp_all
  have ht : (∑ e ∈ M, w e) ≤ ∑ e, u e := by
    refine le_trans (b := ∑ e ∈ M, u e) (sum_le_sum fun e he => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hu _))
    by_cases h : 0 ≤ w e
    · simp [u,he,h]
    simp [u,h,le_of_not_ge h]
  obtain ⟨T,hT,hw⟩ := cover_connection hg h Mᶜ u hu
  let O := (Tᶜ).filter fun e => e ∈ M ∧ 0 ≤ w e
  have ho : O ⊆ M := fun i hi => (mem_filter.mp hi).2.1
  refine ⟨O,ho,connected_mono hT ?_,?_⟩
  · intro i hi
    apply mem_compl.mpr
    intro ha
    exact (mem_union.mp hi).elim (fun h => mem_compl.mp h (ho ha))
      (mem_compl.mp (mem_filter.mp ha).1)
  have he : (∑ e ∈ O, w e) = ∑ e ∈ Tᶜ, u e := by simp [O,sum_filter,u]
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left ht h.1) ?_
  linarith [sum_add_sum_compl T u]

def rungs (g : E → V × V) (r : V → ℝ) (e : E) := r (g e).1 + r (g e).2

/-- The sum of the two prices before the parity correction. -/
def total (g : E → V × V) (M O : Finset E) (H : E → ℝ) (r : V → ℝ) :=
  (∑ e, H e) + (∑ x, r x) + (∑ e ∈ M, H e) -
    2 * ∑ e ∈ O, (H e - rungs g r e)

def railRate (p : ℝ) := (2 - p) / 3

def rungRate (p : ℝ) := 1/2 + p

theorem cheap_pairs (hg : Core g) (v : V)
    (H : E → ℝ) (r : V → ℝ) {p : ℝ} (h : Cover g p) :
    ∃ M O, Perfect g M ∧ O ⊆ M ∧ Connected g Oᶜ ∧
      total g M O H r ≤ 2 * (railRate p * (∑ e, H e) + rungRate p * ∑ x, r x) := by
  obtain ⟨M,hm,hM⟩ := hg.matching H
  obtain ⟨O,ho,hc',hO⟩ := omit_matches hg v M (fun e => H e - rungs g r e) h
  refine ⟨M,O,hm,ho,hc',?_⟩
  have hs : (∑ e ∈ M, rungs g r e) = ∑ v, r v := by
    rw [← sum_coe_sort M]
    exact hm.sum hg.loopless r
  rw [sum_sub_distrib,hs] at hO
  have h₁ := mul_le_mul_of_nonneg_left hM (show 0 ≤ 1 - 2*p by linarith [h.2.1])
  unfold total railRate rungRate
  linarith

#print axioms cheap_pairs

end
end RailBridge.Rungs
