import RemovableCycles.Lift

/-!
# The local bias of one lift

Outside the chosen star, every joint weight stays at most one third.
The chosen pair has weight at least two thirds. A split can separate its two
members only when the original cycle contains both new edges.
-/

namespace RailBridge.RemovableCycles
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {v : V} {m : Finset E → ℝ} {A : Finset E} {e f : E}

/-- Only pairs within one star can exceed the limit. -/
structure AwayLaw (g : E → V × V) (v : V) (m : Finset E → ℝ) : Prop extends Law g m where
  outside : ∀ e f, e ∉ star g v → e ≠ f → joint m e f ≤ 1/3

theorem AwayLaw.blocked (h : AwayLaw g v m) (hb : Blocked g v e f) (hne : e ≠ f) :
    1/3 ≤ joint m e f := by
  obtain ⟨S,_,hs,hb⟩ := hb
  have hsub : ({e,f} : Finset E) ⊆ border g S := hb ▸ inter_subset_right
  have he := hsub (mem_insert_self _ _)
  have hsum := h.cut_sum hs he
  rw [← sum_sdiff hsub, sum_pair hne,h.unit] at hsum
  have hu : ∑ d ∈ border g S \ {e,f}, joint m e d ≤ ∑ _d ∈ border g S \ {e,f}, (1/3 : ℝ) := by
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd,ho⟩ := mem_sdiff.mp hd
    rw [joint_comm]
    exact h.outside d e (fun h => ho (hb ▸ mem_inter.mpr ⟨h,hd⟩))
      (fun h => ho (h.symm ▸ mem_insert_self _ _))
  rw [sum_const,card_sdiff hsub,hs,card_pair hne,nsmul_eq_mul] at hu
  norm_num at hu
  linarith

variable [Fintype V] {p : Fin 4 → E} {a : Fin 4 → Rest v}

theorem lift_weights (h : Incidences g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : Quartic g) {z : Finset (Smaller g v) → ℝ} (hz : Cover (smooth g a) z) :
    ∃ m, AwayLaw g v m ∧ 2/3 ≤ joint m (p 0) (p 1) := by
  have hex (B : Finset (Smaller g v)) : ∃ P, z B ≠ 0 → Pieces g (expand p B) P := by
    by_cases hb : z B = 0
    · exact ⟨∅,fun hn => (hn hb).elim⟩
    obtain ⟨P,hP⟩ := partition_even (expand_even h hl (hz.support _ hb).1.even)
    exact ⟨P,fun _ => hP⟩
  choose P hP using hex
  have rule := joint_divide hP
  refine ⟨divide z P,⟨⟨divide_nonneg hz.nonneg P,?_,?_⟩,?_⟩,?_⟩
  · intro A ha
    obtain ⟨B,hb,hA⟩ := divide_support ha
    obtain ⟨hc,hs⟩ := (hP _ hb).part _ hA
    exact ⟨hc,expand_connected h hl hg (hz.support _ hb).2 hc hs⟩
  · intro e
    rw [rule,← hz.unit (collapse g v p e),joint]
    refine sum_congr rfl fun B _ => ?_
    by_cases hb : z B = 0
    · simp [hb]
    have hB := hP B hb
    have he : (∃ A ∈ P B, e ∈ A ∧ e ∈ A) ↔ collapse g v p e ∈ B := by
      simp only [and_self,← mem_expand]
      exact ⟨fun ⟨A,ha,h⟩ => (hB.part _ ha).2 h,fun h => (hB.unique _ h).exists⟩
    simp only [and_self] at he ⊢
    exact if_congr he rfl rfl
  · intro e f he hne
    apply le_trans _ (hz.pair _ _ (outside_inj h hl he hne))
    rw [rule,joint]
    refine sum_le_sum fun B _ => ?_
    by_cases hb : z B = 0
    · simp [hb]
    split_ifs with ha hc
    · exact le_rfl
    · obtain ⟨A,hA,he,hf⟩ := ha
      have hs := ((hP _ hb).part A hA).2
      exact (hc ⟨mem_expand.mp (hs he),mem_expand.mp (hs hf)⟩).elim
    · exact hz.nonneg B
    · exact le_rfl
  have lower : joint z (.inl false) (.inl false) - joint z (.inl false) (.inl true) ≤
      joint (divide z P) (p 0) (p 1) := by
    rw [rule,joint,joint,← sum_sub_distrib]
    refine sum_le_sum fun B _ => ?_
    by_cases hb : z B = 0
    · simp [hb]
    by_cases h0 : Sum.inl false ∈ B
    · by_cases ht : Sum.inl true ∈ B
      · simp only [h0,ht,and_self,if_true,sub_self]
        exact ite_nonneg (hz.nonneg B) le_rfl
      have hmem : p 0 ∈ expand p B := by simpa [h.at_arm] using h0
      obtain ⟨A,⟨ha,he⟩,_⟩ := (hP _ hb).unique _ hmem
      obtain ⟨hc,hs⟩ := (hP _ hb).part _ ha
      have hall : ∃ A ∈ P B, p 0 ∈ A ∧ p 1 ∈ A :=
        ⟨A,ha,he,mate_mem h hl hc hs he ht⟩
      simp [hall,h0,ht]
    simp only [h0,false_and,if_false,sub_self]
    exact ite_nonneg (hz.nonneg B) le_rfl
  rw [hz.unit] at lower
  linarith [hz.pair (.inl false) (.inl true) (by simp)]

end
end RailBridge.RemovableCycles
