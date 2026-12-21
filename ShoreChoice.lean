import PortSwitch

/-!
# A choice for all shores

If two shores intersect, their union must also be a shore.
Select a maximal shore and a component that prevents a sum of label values there.
Repeat on the shores disjoint from this component.
-/

namespace RailBridge.Uniform.FourPorts

open Finset

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

private theorem one_shore (p : I → Fin 4 → V) (he : EvenTips p)
    {S : Finset V} (hs : Splits p S) :
    ∃ q U, Reorders p q ∧ Preserves q ∧ Closed p U ∧ (S ∩ U).Nonempty ∧
      (∀ W : Finset V, Closed p W → (W ∩ U).Nonempty → U ⊆ W) ∧ ¬ Represents q U S := by
  let s : V → ℤ := fun v => if v ∈ S then 1 else 0
  have hbad : ¬ Whole p s := by
    obtain ⟨i, j, k, hj, hk⟩ := hs
    intro h
    simpa [s, hj, hk] using h i j k
  obtain ⟨q, i, hr, hp, hc, hm⟩ := minimum_crossing p (preserve_links p he) s hbad
  obtain ⟨U, hu, hcl, hcomp⟩ := port_component p (q i 0)
  have ht (j) : q i j ∈ U := hr.closed hcl i 0 j hu
  have hsu : (S ∩ U).Nonempty := by
    by_cases h0 : q i 0 ∈ S
    · exact ⟨_, mem_inter.mpr ⟨h0, hu⟩⟩
    · have h1 : q i 1 ∈ S := by
        by_contra hn
        exact hc (by simp [s, h0, hn])
      exact ⟨_, mem_inter.mpr ⟨h1, ht 1⟩⟩
  rcases port_switch (hr.even he) hp i (hr.closed hcl) ht s (S := S)
      (fun _ => rfl) hc hm with h | h
  · exact ⟨q, U, hr, hp, hcl, hsu, hcomp, h⟩
  · exact ⟨_, U, hr.trans (change_order q i flipVisits), flip_preserves hp i, hcl, hsu, hcomp, h⟩

/-- Each closed set that contains a shore has a test that fails for sums of labels.
The test is constant on each shore in the set. -/
theorem shore_choice (p : I → Fin 4 → V) (he : EvenTips p) (A : Finset (Finset V))
    (hu : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty → S ∪ T ∈ A)
    (hx : ∀ S ∈ A, Splits p S) :
    ∃ q, Reorders p q ∧ Preserves q ∧
      ∀ W : Finset V, Closed p W → (∃ T ∈ A, T ⊆ W) →
        ∃ S ∈ A, (∀ T ∈ A, T ⊆ W → T ⊆ S ∨ Disjoint T S) ∧ ¬ Represents q W S := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨S, hs, hmax⟩ := exists_max_image A card ha
      obtain ⟨q, U, hq, cq, hU, hsu, hcomp, htest⟩ := one_shore p he (hx S hs)
      let B := A.filter fun T => Disjoint T U
      have hBA : B ⊂ A := by
        refine ⟨filter_subset _ _, fun h => ?_⟩
        obtain ⟨v, hv⟩ := hsu
        exact disjoint_left.mp (mem_filter.mp (h hs)).2
          (mem_inter.mp hv).1 (mem_inter.mp hv).2
      have hub : ∀ X ∈ B, ∀ Y ∈ B, (X ∩ Y).Nonempty → X ∪ Y ∈ B := by
        intro X hX Y hY hxy
        obtain ⟨hxA, hxU⟩ := mem_filter.mp hX
        obtain ⟨hyA, hyU⟩ := mem_filter.mp hY
        exact mem_filter.mpr ⟨hu X hxA Y hyA hxy, disjoint_union_left.mpr ⟨hxU, hyU⟩⟩
      obtain ⟨t, ht, ct, htest'⟩ := ih B hBA hub fun T hT => hx T (hBA.subset hT)
      obtain ⟨u, hr, cr, hq', ht'⟩ := splice_links hq ht cq ct hU
      refine ⟨u, hr, cr, ?_⟩
      rintro W hW ⟨T, hT, hTW⟩
      by_cases hw : (W ∩ U).Nonempty
      · have huw := hcomp W hW hw
        refine ⟨S, hs, ?_, ?_⟩
        · intro X hX _
          by_cases hxs : Disjoint X S
          · exact Or.inr hxs
          · have hne : (S ∩ X).Nonempty := by
              obtain ⟨x, hx', hs'⟩ := not_disjoint_iff.mp hxs
              exact ⟨x, mem_inter.mpr ⟨hs', hx'⟩⟩
            have heq : S = S ∪ X :=
              eq_of_subset_of_card_le subset_union_left (hmax _ (hu _ hs _ hX hne))
            exact Or.inl (heq.symm ▸ subset_union_right : X ⊆ S)
        · rintro ⟨a, b, hab, hsum⟩
          exact htest (splice_values hq hr hU hq' Subset.rfl
            ⟨a, b, hab, fun x h => hsum x (huw h)⟩)
      · have hd : Disjoint W U := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hw)
        have hsub : ∀ X ∈ A, X ⊆ W → X ∈ B :=
          fun _ hX hXW => mem_filter.mpr ⟨hX, hd.mono_left hXW⟩
        obtain ⟨Y, hY, hc, hn⟩ := htest' W hW ⟨T, hsub T hT hTW, hTW⟩
        refine ⟨Y, hBA.subset hY, fun X hX hXW => hc X (hsub X hX hXW) hXW, ?_⟩
        have hUc : Closed p Uᶜ := by
          intro i j k hj
          exact mem_compl.mpr fun hk => mem_compl.mp hj (hU i k j hk)
        exact fun h => hn (splice_values ht hr hUc (fun i hi => ht' i (mem_compl.mp hi))
          (fun _ hx => mem_compl.mpr (disjoint_left.mp hd hx)) h)
    · obtain ⟨q, hr, hp⟩ := preserve_links p he
      exact ⟨q, hr, hp, fun _ _ ⟨T, hT, _⟩ => (ha ⟨T, hT⟩).elim⟩

#print axioms shore_choice

end RailBridge.Uniform.FourPorts
