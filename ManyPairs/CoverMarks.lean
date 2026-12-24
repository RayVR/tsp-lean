import ManyPairs.ExchangeRows
import ManyPairs.LiftEven

/-!
# Balance the unmarked vertices with fixed pair frequencies
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y : Finset E} {t : V}
variable {J : Type} [Fintype J] [DecidableEq J]
    {v : J → V} {M : J → Finset E}

omit [Fintype V] in
private theorem split_four (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v) :
    ∀ u, (star (manySplit g v M) u).card ≤ 4 := by
  rintro (x|j)
  · by_cases h : ∃ j, v j = x
    · obtain ⟨i,rfl⟩ := h
      rw [manySplit_other_star hl v M hv i,card_insert_of_not_mem (by simp),
        card_image_of_injective _ Sum.inl_injective,card_sdiff (hm i).1,(hm i).2]
      have := hd (v i)
      omega
    rw [manySplit_full_star hl v M x (by simpa using h),
      card_image_of_injective _ Sum.inl_injective]
    exact hd x
  · rw [manySplit_mark_star hl v M hm hv j,card_insert_of_not_mem (by simp),
      card_image_of_injective _ Sum.inl_injective,(hm j).2]
    decide

omit [Fintype V] in
private theorem full_inter
    (hl : ∀ e, (g e).1 ≠ (g e).2) (v : J → V) (M : J → Finset E)
    (D : Finset (E ⊕ J)) (x : V) (hx : ∀ j, v j ≠ x) :
    (D ∩ star (manySplit g v M) (.inl x)).card =
      ((univ.filter fun e => Sum.inl e ∈ D) ∩ star g x).card := by
  rw [manySplit_full_star hl v M x hx]
  have he :
      D ∩ (star g x).image Sum.inl =
        ((univ.filter fun e => Sum.inl e ∈ D) ∩ star g x).image Sum.inl := by
    ext a
    cases a with
    | inl e => simp [and_comm]
    | inr j => simp
  rw [he,card_image_of_injective _ Sum.inl_injective]

/-- The row count, all edge counts and all marked separation counts stay fixed.
No unmarked vertex has both a row of degree zero and a row of degree four. -/
theorem balance_unmarked {I : Type} [Fintype I]
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v)
    {X : I → Finset E} (hx : ∀ i, EvenState g (X i)) :
    ∃ Y : I → Finset E,
      (∀ i, EvenState g (Y i)) ∧
      (∀ e, (∑ i, if e ∈ Y i then 1 else 0 : ℕ) =
        ∑ i, if e ∈ X i then 1 else 0) ∧
      (∀ j, (∑ i, if Odd (Y i ∩ M j).card then 1 else 0 : ℕ) =
        ∑ i, if Odd (X i ∩ M j).card then 1 else 0) ∧
      ∀ x, (∀ j, v j ≠ x) →
        ∀ i j, (Y i ∩ star g x).card = 0 → (Y j ∩ star g x).card ≠ 4 := by
  choose W hW hw hmW using fun i => manySplit_lift hl hm hv (hx i)
  obtain ⟨U,hU,hu,hcov⟩ := balance_rows (manySplit_loopless hl v M)
    (split_four hl hd hm hv) hW
  let Y (i : I) := univ.filter fun e => Sum.inl e ∈ U i
  have hy (i : I) : EvenState g (Y i) := manySplit_project_edges _ v M (hU i)
  have hcount (e : E) : (∑ i, if e ∈ Y i then 1 else 0 : ℕ) =
      ∑ i, if e ∈ X i then 1 else 0 := by
    simpa only [Y,mem_filter,mem_univ,true_and,hw] using hu (.inl e)
  refine ⟨Y,hy,hcount,?_,?_⟩
  · intro j
    have hdis : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j) :=
      fun _ _ h h' => (h (hv h')).elim
    have hodd (i : I) := manySplit_project_pair (U i) hl v M
      (fun j => (hm j).1) hdis (hU i) j
    simpa only [Y,hodd,hmW] using hu (.inr j)
  · intro x hfree i j
    have hfull (j : I) : (U j ∩ star (manySplit g v M) (.inl x)).card =
        (Y j ∩ star g x).card := full_inter hl v M (U j) x hfree
    rw [← hfull,← hfull]
    exact hcov (.inl x) i j

#print axioms balance_unmarked

end
end RailBridge.Paired
