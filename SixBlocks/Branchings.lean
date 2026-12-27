import SixBlocks.Exits

/-!
# Disjoint connected choices of outgoing arcs

The proof uses the cut argument of Edmonds and Lovász with the arcs reversed.
Add one arc at the root to each tree. Then each vertex has an exit in each set.
-/

namespace RailBridge.SixBlock
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : E → V × V} {r : V} {k : ℕ} {A : Finset E}

private theorem first_choice (ha : Width g r A (k + 1))
    (hr : k + 1 ≤ (A.filter fun e => (g e).1 = r).card) :
    ∃ T ⊆ A, Connected g T ∧ (∀ v : V, ∃ e ∈ T, (g e).1 = v) ∧
      Width g r (A \ T) k ∧ k ≤ ((A \ T).filter fun e => (g e).1 = r).card := by
  classical
  obtain ⟨a,ha'⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega) hr)
  obtain ⟨haA,har⟩ := mem_filter.mp ha'
  let valid (R : Finset V) (T : Finset E) :=
    r ∈ R ∧ T ⊆ A ∧ (∀ e ∈ T, (g e).1 ∈ R) ∧ (∀ v ∈ R, ∃ e ∈ T, (g e).1 = v) ∧
    (∀ f : V → Bool, (∀ e ∈ T, f (g e).1 = f (g e).2) → ∀ v ∈ R, f v = f r) ∧
    Width g r (A \ T) k ∧ T.filter (fun e => (g e).1 = r) = {a}
  let sets := univ.filter fun R => ∃ T, valid R T
  have hn : sets.Nonempty := by
    refine ⟨{r},mem_filter.mpr ⟨mem_univ _,{a},mem_singleton_self _,singleton_subset_iff.mpr haA,
      by simp [har],by simp [har],by simp,?_,by simp [filter_singleton,har]⟩⟩
    intro S hs hS
    have he : exits g (A \ {a}) S = exits g A S := by
      ext e
      by_cases h : e = a
      · subst e
        simp [exits,har,hS]
      simp [exits,h]
    rw [he]
    exact le_trans (Nat.le_succ k) (ha S hs hS)
  obtain ⟨R,hR,hmax⟩ := exists_max_image sets card hn
  obtain ⟨T,hrr,hA,hT,hit,hf,hk,hroot⟩ := (mem_filter.mp hR).2
  have hall : R = univ := by
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨e,he,ho,hi,hw⟩ := reserve_arc ha hrr
      (fun f hf h => mem_sdiff.mpr ⟨hf,fun h' => h (hT f h')⟩) hk hne
    have hv : valid (insert (g e).1 R) (insert e T) := by
      refine ⟨mem_insert_of_mem hrr,insert_subset (mem_sdiff.mp he).1 hA,?_,?_,?_,?_,?_⟩
      · intro w h
        rcases mem_insert.mp h with rfl|h'
        · exact mem_insert_self _ _
        exact mem_insert_of_mem (hT w h')
      · intro v h
        rcases mem_insert.mp h with rfl|h'
        · exact ⟨_,mem_insert_self _ _,rfl⟩
        obtain ⟨w,hw,heq⟩ := hit v h'
        exact ⟨w,mem_insert_of_mem hw,heq⟩
      · intro f h v hv
        have hx := hf f fun w hw => h w (mem_insert_of_mem hw)
        rcases mem_insert.mp hv with rfl|h'
        · exact (h e (mem_insert_self _ _)).trans (hx _ hi)
        exact hx v h'
      · rwa [show A \ insert e T = (A \ T).erase e by ext; simp; tauto]
      have hnr : (g e).1 ≠ r := fun h => ho (h.symm ▸ hrr)
      simp [filter_insert,hnr,hroot]
    have hl := hmax _ (mem_filter.mpr ⟨mem_univ _,_,hv⟩)
    rw [card_insert_of_not_mem ho] at hl
    omega
  subst R
  refine ⟨T,hA,fun f h i j => (hf f h i (mem_univ _)).trans (hf f h j (mem_univ _)).symm,
    fun v => hit v (mem_univ _),hk,?_⟩
  have he : ((A \ T).filter fun e => (g e).1 = r) =
      (A.filter fun e => (g e).1 = r) \ (T.filter fun e => (g e).1 = r) := by
    ext
    simp
    tauto
  rw [he,hroot,sdiff_singleton_eq_erase,card_erase_of_mem ha']
  omega

/-- Each selected set is connected and supplies an arc at each tail.
The sets are pairwise disjoint. -/
theorem choices_of_exits (ha : Width g r A k)
    (hr : k ≤ (A.filter fun e => (g e).1 = r).card) :
    ∃ W : Fin k → Finset E, (∀ i, W i ⊆ A ∧ Connected g (W i) ∧
      ∀ v : V, ∃ e ∈ W i, (g e).1 = v) ∧
      ∀ i j : Fin k, ∀ e ∈ W i, e ∈ W j → i = j := by
  induction k generalizing A with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨T,hT,hc,hv,hk,hr'⟩ := first_choice ha hr
    obtain ⟨D,hd,hdis⟩ := ih hk hr'
    refine ⟨Fin.cases T D,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hT,hc,hv⟩
      | succ i =>
        simpa using And.intro ((hd i).1.trans sdiff_subset) (hd i).2
    intro i j e hi hj
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cases_zero,
      Fin.cases_succ] at hi hj
    · rfl
    · exact absurd hi (mem_sdiff.mp ((hd _).1 hj)).2
    · exact absurd hj (mem_sdiff.mp ((hd _).1 hi)).2
    exact congrArg Fin.succ (hdis _ _ e hi hj)

#print axioms choices_of_exits

end
end RailBridge.SixBlock
