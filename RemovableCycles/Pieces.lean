import RemovableCycles.Basic

/-!
# Split an even set into cycles

The cycles partition the edges. The split preserves each edge weight.
Two edges can only lose joint weight.
-/

namespace RailBridge.RemovableCycles
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {v : V} {m : Finset E → ℝ} {A : Finset E} {e f : E}

structure Pieces (g : E → V × V) (X : Finset E) (P : Finset (Finset E)) : Prop where
  part : ∀ A ∈ P, Circuit g A ∧ A ⊆ X
  unique : ∀ e ∈ X, ∃! A, A ∈ P ∧ e ∈ A

omit [DecidableEq V] [Fintype E] in
theorem partition_even (h : EvenState g A) : ∃ P, Pieces g A P := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
  by_cases hn : A.Nonempty
  · let S := A.powerset.filter fun B => B.Nonempty ∧ EvenState g B
    have hs : A ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hn,h⟩
    obtain ⟨B,hb,hmin⟩ := exists_min_image S card ⟨A,hs⟩
    obtain ⟨hba,hne,he⟩ := mem_filter.mp hb
    have hsub := mem_powerset.mp hba
    have hc : Circuit g B := by
      refine ⟨hne,he,fun D hd hn' he' => eq_of_subset_of_card_le hd ?_⟩
      exact hmin D (mem_filter.mpr ⟨mem_powerset.mpr (hd.trans hsub),hn',he'⟩)
    obtain ⟨P,hp⟩ := ih _ (sdiff_ssubset hsub hne) (rest_even h he hsub)
    refine ⟨insert B P, ?_, ?_⟩
    · intro D hD
      rcases mem_insert.mp hD with rfl | hD
      · exact ⟨hc,hsub⟩
      exact ⟨(hp.part _ hD).1,(hp.part _ hD).2.trans sdiff_subset⟩
    · intro e he
      by_cases he' : e ∈ B
      · refine ⟨B,⟨mem_insert_self _ _,he'⟩,?_⟩
        rintro D ⟨hD,hd⟩
        exact (mem_insert.mp hD).resolve_right fun hh =>
          (mem_sdiff.mp ((hp.part _ hh).2 hd)).2 he'
      obtain ⟨C,⟨hC,hc⟩,hu⟩ := hp.unique e (mem_sdiff.mpr ⟨he,he'⟩)
      refine ⟨C,⟨mem_insert_of_mem hC,hc⟩,?_⟩
      rintro D ⟨hD,hd⟩
      exact hu D ⟨(mem_insert.mp hD).resolve_left (fun hx => he' (hx ▸ hd)),hd⟩
  · exact ⟨∅,fun _ ha => (not_mem_empty _ ha).elim, fun e he => (hn ⟨e,he⟩).elim⟩

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Each cycle in the partition gets the full weight of its parent. -/
def divide (p : Finset D → ℝ) (P : Finset D → Finset (Finset E)) (A : Finset E) : ℝ :=
  ∑ B, if A ∈ P B then p B else 0

omit [DecidableEq V] [Fintype E] [DecidableEq D] in
theorem divide_nonneg {p : Finset D → ℝ} (hp : ∀ B, 0 ≤ p B)
    (P : Finset D → Finset (Finset E)) (A : Finset E) : 0 ≤ divide p P A :=
  sum_nonneg fun B _ => ite_nonneg (hp B) le_rfl

omit [DecidableEq V] [Fintype E] [DecidableEq D] in
theorem divide_support {p : Finset D → ℝ} {P : Finset D → Finset (Finset E)}
    (h : divide p P A ≠ 0) : ∃ B, p B ≠ 0 ∧ A ∈ P B := by
  by_contra! hn
  apply h
  refine sum_eq_zero fun B _ => ?_
  by_cases hb : p B = 0
  · simp [hb]
  simp [hn B hb]

omit [DecidableEq V] [DecidableEq D] in
theorem joint_divide {p : Finset D → ℝ} {P : Finset D → Finset (Finset E)}
    {X : Finset D → Finset E} (hp : ∀ B, p B ≠ 0 → Pieces g (X B) (P B)) (e f : E) :
    joint (divide p P) e f =
      ∑ B, if ∃ A ∈ P B, e ∈ A ∧ f ∈ A then p B else 0 := by
  classical
  unfold joint divide
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  by_cases hb : p B = 0
  · simp [hb]
  have h := hp B hb
  split_ifs with hex
  · obtain ⟨A,ha,he,hf⟩ := hex
    rw [sum_eq_single_of_mem A (mem_univ A)]
    · simp [he,hf,ha]
    intro C _ hn
    by_cases hc : C ∈ P B
    · have hn' : e ∉ C := fun hce => hn
        ((h.unique e ((h.part _ ha).2 he)).unique ⟨hc,hce⟩ ⟨ha,he⟩)
      simp [hn']
    simp [hc]
  · refine sum_eq_zero fun A _ => ?_
    by_cases ha : A ∈ P B
    · simp [show ¬(e ∈ A ∧ f ∈ A) from fun h => hex ⟨A,ha,h⟩]
    simp [ha]

end
end RailBridge.RemovableCycles
