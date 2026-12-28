import RemovableCycles.Cover
import CycleMidpoint.Contacts

/-!
# Detours with a connected even remainder

Condition the same cover on any one edge. Delete that edge from the selected circuit.
Each other edge occurs with probability at most one third in the resulting path.
The remaining edges form a connected even spanning subgraph in every outcome.
-/

namespace RailBridge.RemovableCycles
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {v : V} {m : Finset E → ℝ} {A : Finset E} {e f : E}

def through (m : Finset E → ℝ) (e : E) (A : Finset E) : ℝ :=
  if e ∈ A then m A else 0

omit [DecidableEq V] in
theorem Cover.total (h : Cover g m) (e : E) : ∑ A, through m e A = 1 := by
  simpa only [joint,and_self,through] using h.unit e

omit [DecidableEq V] in
theorem use_path (m : Finset E → ℝ) (hne : e ≠ f) :
    (∑ A, if f ∈ A.erase e then through m e A else 0) = joint m e f := by
  apply sum_congr rfl
  intro A _
  by_cases he : e ∈ A <;> simp [through,hne.symm,he]

variable [Fintype V]

theorem Cover.path (h : Cover g m) (hg : Quartic g) (ha : through m e A ≠ 0) :
    e ∈ A ∧ Circuit g A ∧ Ends g (A.erase e) (g e).1 (g e).2 ∧
    EvenState g Aᶜ ∧ Connected g Aᶜ := by
  have he : e ∈ A := by
    by_contra he
    simp [through,he] at ha
  obtain ⟨hc,hc'⟩ := h.support A (by simpa [through,he] using ha)
  refine ⟨he,hc,?_,?_,hc'⟩
  · have he' : Ends g {e} (g e).1 (g e).2 := fun F => sum_singleton _ _
    simpa only [sdiff_singleton_eq_erase] using he'.rest (singleton_subset_iff.mpr he) hc.even
  · simpa using rest_even (quartic_even hg) hc.even (subset_univ A)

omit [DecidableEq V] [Fintype V] in
theorem Cover.price (h : Cover g m) (e : E) {w : E → ℝ} (hw : ∀ f, 0 ≤ w f) :
    (∑ A, through m e A * ∑ f ∈ A.erase e, w f) ≤ (∑ f ∈ univ.erase e, w f) / 3 := by
  have hpath (A : Finset E) :
      through m e A * ∑ f ∈ A.erase e, w f =
      ∑ f ∈ univ.erase e, (if f ∈ A.erase e then through m e A else 0) * w f := by
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter]
    rw [inter_eq_right.mpr (erase_subset_erase e (subset_univ A)),mul_sum]
  simp_rw [hpath]
  rw [sum_comm,sum_div]
  refine sum_le_sum fun f hf => ?_
  have hn := (mem_erase.mp hf).1.symm
  rw [← sum_mul,use_path _ hn]
  exact (mul_le_mul_of_nonneg_right (h.pair _ _ hn) (hw f)).trans (by linarith)

/-- All prices use the same law. A cheapest detour in its support attains the bound. -/
theorem detour (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (e : E)
    {w : E → ℝ} (hw : ∀ f, 0 ≤ w f) :
    ∃ A, e ∈ A ∧ Circuit g A ∧ Ends g (A.erase e) (g e).1 (g e).2 ∧
      EvenState g Aᶜ ∧ Connected g Aᶜ ∧
      3 * (∑ f ∈ A.erase e, w f) ≤ ∑ f ∈ univ.erase e, w f := by
  obtain ⟨m,h⟩ := exists_cover hg hl
  let S := univ.filter fun A => through m e A ≠ 0
  have hs : S.Nonempty := by
    by_contra hn
    have hz : ∑ A, through m e A = 0 := sum_eq_zero fun A ha => by
      by_contra h'
      exact hn ⟨A,mem_filter.mpr ⟨ha,h'⟩⟩
    rw [h.total] at hz
    exact one_ne_zero hz
  obtain ⟨A,ha,hm⟩ := exists_min_image S (fun A => ∑ f ∈ A.erase e, w f) hs
  obtain ⟨he,hc,hp,hev,hcon⟩ := h.path hg (mem_filter.mp ha).2
  refine ⟨A,he,hc,hp,hev,hcon,?_⟩
  have hmin : (∑ f ∈ A.erase e, w f) ≤ (∑ f ∈ univ.erase e, w f) / 3 := by
    apply le_trans _ (h.price e hw)
    conv_lhs => rw [← one_mul (∑ f ∈ A.erase e, w f),← h.total e,sum_mul]
    refine sum_le_sum fun B hb => ?_
    by_cases hB : through m e B = 0
    · simp [hB]
    exact mul_le_mul_of_nonneg_left (hm B (mem_filter.mpr ⟨hb,hB⟩)) (ite_nonneg (h.nonneg B) le_rfl)
  linarith

#print axioms detour

end
end RailBridge.RemovableCycles
