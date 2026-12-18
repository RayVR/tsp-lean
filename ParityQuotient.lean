import ParityBudget

/-!
# Which partitions need a test?

Check each edge budget and the edges between the blocks of a vertex partition.
A partition common to all states is sufficient.
-/

namespace RailBridge

open Finset TSPRealTours

noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {b : E → ℝ}

variable [Nonempty V]

omit [Fintype E] in
/-- The mean use of a single edge cannot exceed its budget. -/
theorem ParityBounds.edge (h : ParityBounds g S p b) (e : E) : Use p S e ≤ b e := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hh := parity_bounds_iff.mp h {e} (fun _ _ => v) (fun _ _ _ => rfl)
  have hsingle : univ.image (fun _ : V => v) = {v} := by
    ext x
    simp [eq_comm]
  simp [hsingle] at hh
  linarith

/-- Test only the edges between the blocks of a partition. -/
theorem parity_quotient_iff : ParityBounds g S p b ↔
    (∀ e, Use p S e ≤ b e) ∧
    ∀ (q : V → V) (h : I → V → V),
      (∀ i e, e ∈ S i → h i (g e).1 = h i (g e).2) →
      (∀ i x y, q x = q y → h i x = h i y) →
      (∑ i, p i * (((univ.image (h i)).card - 1 : ℕ) : ℝ)) ≤
        ∑ e ∈ univ.filter (fun e => q (g e).1 ≠ q (g e).2), (b e - Use p S e) / 2 := by
  constructor
  · intro h
    refine ⟨h.edge, fun q f hf hq => ?_⟩
    apply parity_bounds_iff.mp h _ f
    intro i e he
    rcases he with he | he
    · exact hf i e he
    · exact hq i _ _ (by simpa using he)
  · rintro ⟨hb, H⟩
    apply parity_bounds_iff.mpr
    intro P h hh
    let r := fun x i => h i x
    let q := Function.invFun r ∘ r
    have hq (x : V) : r (q x) = r x := Function.invFun_eq ⟨x, rfl⟩
    have hfin (i : I) (x y : V) (hxy : q x = q y) : h i x = h i y :=
      congrFun ((hq x).symm.trans ((congrArg r hxy).trans (hq y))) i
    refine (H q h (fun i e he => hh i e (Or.inl he)) hfin).trans ?_
    apply sum_le_sum_of_subset_of_nonneg
    · intro e he
      by_contra heP
      exact (mem_filter.mp he).2 (congrArg (Function.invFun r)
        (funext fun i => hh i e (Or.inr heP)))
    · exact fun e _ _ => div_nonneg (sub_nonneg.mpr (hb e)) (by norm_num)

#print axioms parity_quotient_iff

end
end RailBridge
