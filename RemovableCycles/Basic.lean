import CycleMidpoint.Blocks

/-!
# Fractional covers by cycles whose deletion preserves connectivity

Each edge has weight one. Two different edges have joint weight at most one third.
Equality holds if the two edges belong to the same cut of size four.
-/

namespace RailBridge.RemovableCycles
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {v : V} {m : Finset E → ℝ} {A : Finset E} {e f : E}

/-- Total weight of the cycles that contain both edges. -/
def joint (m : Finset E → ℝ) (e f : E) : ℝ :=
  ∑ A, if e ∈ A ∧ f ∈ A then m A else 0

structure Law (g : E → V × V) (m : Finset E → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ m A
  support : ∀ A, m A ≠ 0 → Circuit g A ∧ Connected g Aᶜ
  unit : ∀ e, joint m e e = 1

structure Cover (g : E → V × V) (m : Finset E → ℝ) : Prop extends Law g m where
  pair : ∀ e f, e ≠ f → joint m e f ≤ 1/3

omit [DecidableEq V] in
theorem joint_comm (m : Finset E → ℝ) (e f : E) : joint m e f = joint m f e := by
  simp only [joint, and_comm]

omit [DecidableEq V] in
theorem joint_nonneg (h : Law g m) (e f : E) : 0 ≤ joint m e f :=
  sum_nonneg fun A _ => ite_nonneg (h.nonneg A) le_rfl

omit [DecidableEq V] in
theorem joint_sum (m : Finset E → ℝ) (e : E) (D : Finset E) :
    ∑ f ∈ D, joint m e f =
      ∑ A, if e ∈ A then (A ∩ D).card * m A else 0 := by
  unfold joint
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : e ∈ A
  · simp only [h, true_and, if_true, ← sum_filter, filter_mem_eq_inter, inter_comm D A,
      sum_const, nsmul_eq_mul]
  · simp [h]

theorem two_on_cut (ha : EvenState g A) (hc : Connected g Aᶜ) {U : Finset V}
    (hu : (border g U).card = 4) (he : e ∈ border g U) (hae : e ∈ A) :
    (A ∩ border g U).card = 2 := by
  have hlt : (A ∩ border g U).card < (border g U).card := by
    apply card_lt_card
    refine ⟨inter_subset_right, fun hs => ?_⟩
    have h := hc (fun v => decide (v ∈ U)) (by
      intro d hd
      have hn : d ∉ border g U := fun h => mem_compl.mp hd (mem_inter.mp (hs h)).1
      simpa [mem_border] using hn) (g e).1 (g e).2
    exact mem_border.mp he (by simpa using h)
  have hp := card_pos.mpr (show (A ∩ border g U).Nonempty from ⟨e, mem_inter.mpr ⟨hae,he⟩⟩)
  have hev := Nat.even_iff.mp (even_inter_border ha U)
  omega

theorem Law.cut_sum (h : Law g m) {U : Finset V} (hu : (border g U).card = 4)
    (he : e ∈ border g U) : ∑ f ∈ border g U, joint m e f = 2 := by
  rw [joint_sum, show (2 : ℝ) = 2 * joint m e e by rw [h.unit, mul_one], joint, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  by_cases ha : m A = 0
  · simp [ha]
  by_cases he' : e ∈ A
  · obtain ⟨hA,hc⟩ := h.support A ha
    simp [he', two_on_cut hA.even hc hu he he']
  · simp [he']

theorem Cover.tight (h : Cover g m) {U : Finset V} (hu : (border g U).card = 4)
    (he : e ∈ border g U) (hf : f ∈ border g U) (hne : e ≠ f) :
    joint m e f = 1/3 := by
  let T := (border g U).erase e
  have ht : T.card = 3 := by rw [card_erase_of_mem he, hu]
  have hs : ∑ d ∈ T, joint m e d = 1 := by
    have hh := sum_erase_add _ (joint m e) he
    rw [h.cut_sum hu he, h.unit] at hh
    exact add_right_cancel (hh.trans (by norm_num : (2 : ℝ) = 1 + 1))
  by_contra hn
  have hh : ∑ d ∈ T, joint m e d < ∑ _d ∈ T, (1/3 : ℝ) :=
    sum_lt_sum (fun d hd => h.pair _ _ (mem_erase.mp hd).1.symm)
      ⟨f, mem_erase.mpr ⟨hne.symm,hf⟩, lt_of_le_of_ne (h.pair _ _ hne) hn⟩
  rw [hs, sum_const, ht, nsmul_eq_mul] at hh
  norm_num at hh

omit [DecidableEq E] in
theorem star_border (g : E → V × V) (v : V) : star g v = border g {v} := by
  ext e
  simp [Paired.star]

theorem Law.star_sum (h : Law g m) (hg : Quartic g) (he : e ∈ star g v) :
    ∑ f ∈ star g v, joint m e f = 2 := by
  rw [star_border] at he ⊢
  exact h.cut_sum (by rw [← star_border,hg.degree]) he

end
end RailBridge.RemovableCycles
