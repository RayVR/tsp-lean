import DisjointLegs

/-!
# Two legs in a subset

Three legs have the same ends `o` and `m`.
The set `W` contains all arms and the first two legs.
One index `j` keeps the graph connected after the local edge switch in `W`.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- This theorem gives an index `j` that keeps the graph connected after the local edge switch in `W`. -/
theorem two_legs (X C W : Finset E) (o m : V) (a : Fin 3 → E)
    (L : Fin 3 → Finset E)
    (hA : ∀ j, a j ∉ C)
    (hroot : ∀ j, L j ∩ border g {o} = {a j})
    (hp : ∀ j, ∀ f : V → ZMod 2,
      (∑ e ∈ L j, (f (g e).1 + f (g e).2)) = f o + f m)
    (hd : ∀ j k, j ≠ k → Disjoint (L j) (L k))
    (hw : univ.image a ⊆ W)
    (hpw : ∀ j, j = 0 ∨ j = 1 → L j ⊆ W)
    (hx : X ∩ border g {o} = ∅)
    (hc : Connected g (X ∪ univ.image a)) :
    ∃ j, Connected g (X ∪ (W ∩ symmDiff C ((univ.erase j).biUnion L))) := by
  have haL (j) : a j ∈ L j := by
    have ht : a j ∈ L j ∩ border g {o} := by rw [hroot j]; simp
    exact (mem_inter.mp ht).1
  obtain ⟨ha', hu'⟩ := leg_switch C L a hd haL hA
  refine arm_choice X o m a L (fun j => W ∩ symmDiff C ((univ.erase j).biUnion L))
    hx hc hroot hp ?_ ⟨0, 1, by decide, ?_⟩
  · intro i j hij
    exact mem_inter.mpr ⟨hw (mem_image_of_mem a (mem_univ j)), (mem_inter.mp (ha' i j hij)).2⟩
  · intro k hk e he hne
    have heW : e ∈ W := hpw k hk he
    rcases hu' k e he hne with h1 | h2
    · exact Or.inl (mem_inter.mpr ⟨heW, (mem_inter.mp h1).2⟩)
    · exact Or.inr fun l hlk => mem_inter.mpr ⟨heW, (mem_inter.mp (h2 l hlk)).2⟩

#print axioms two_legs

end RailBridge.Uniform

/-!
## Successive changes at stars

At each step, protect two legs and the three arms of one star.
The third leg may use edges that change color again at a subsequent star.
Each step keeps a connected set for each color.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Each nonempty set of stars must have a star with two legs free of the other stars. -/
theorem priority_legs (s : Finset I) (X B Y : Finset E) (o m : I → V)
    (a : I → Fin 3 → E) (L : I → Fin 3 → Finset E) (W : I → Finset E)
    (he : EvenState g univ) (hy : EvenState g Y)
    (hXY : X ⊆ Y) (hBY : B ⊆ Yᶜ)
    (hx : ∀ i, Disjoint X (univ.biUnion (L i)))
    (hb : ∀ i, Disjoint B (univ.biUnion (L i)))
    (hxo : ∀ i ∈ s, X ∩ border g {o i} = ∅)
    (hbo : ∀ i ∈ sᶜ, B ∩ border g {o i} = ∅)
    (hA : ∀ i ∈ s, ∀ j, a i j ∉ Y)
    (hB : ∀ i ∈ sᶜ, ∀ j, a i j ∉ Yᶜ)
    (hroot : ∀ i j, L i j ∩ border g {o i} = {a i j})
    (hsep : ∀ i k, i ≠ k → (univ.biUnion (L k)) ∩ border g {o i} = ∅)
    (hp : ∀ i j, ∀ f : V → ZMod 2,
      (∑ e ∈ L i j, (f (g e).1 + f (g e).2)) = f (o i) + f (m i))
    (hd : ∀ i j k, j ≠ k → Disjoint (L i j) (L i k))
    (hw : ∀ i, univ.image (a i) ⊆ W i)
    (hpw : ∀ i j, j = 0 ∨ j = 1 → L i j ⊆ W i)
    (hwp : ∀ i, W i ⊆ univ.biUnion (L i))
    (hn : ∀ t : Finset I, t.Nonempty → ∃ i ∈ t,
      ∀ k ∈ t, k ≠ i → Disjoint (W i) (univ.biUnion (L k)))
    (hr : Connected g (X ∪ s.biUnion fun i => univ.image (a i)))
    (hc : Connected g (B ∪ sᶜ.biUnion fun i => univ.image (a i))) :
    ∃ Z, Connected g Z ∧ EvenState g Z ∧ Connected g Zᶜ ∧ EvenState g Zᶜ := by
  let A := fun i => univ.image (a i)
  let P := fun i => univ.biUnion (L i)
  let change := fun i j => (univ.erase j).biUnion (L i)
  let enough := fun (t u : Finset I) (C : Finset E) =>
    ∃ F ⊆ C, (∀ k ∈ t, Disjoint F (P k)) ∧
      (∀ k ∈ t ∩ u, F ∩ border g {o k} = ∅ ∧ ∀ j, a k j ∉ C) ∧
      Connected g (F ∪ (t ∩ u).biUnion A)
  have hch (i j) : change i j ⊆ P i := by
    intro e he
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨l, mem_univ l, hl⟩
  have hend (i k) (hik : i ≠ k) (e) (he : e ∈ P k) : e ∉ border g {o i} := by
    intro h
    have ht := mem_inter.mpr ⟨he, h⟩
    rw [show P k ∩ border g {o i} = ∅ from hsep i k hik] at ht
    exact not_mem_empty e ht
  have go (t u : Finset I) (C : Finset E) (hpC : EvenState g C)
      (hC : enough t u C) (hD : enough t uᶜ Cᶜ) :
      ∃ Z, Connected g Z ∧ EvenState g Z ∧ Connected g Zᶜ ∧ EvenState g Zᶜ := by
    induction t using Finset.strongInductionOn generalizing C with
    | _ t ih =>
      by_cases ht : t.Nonempty
      · obtain ⟨i, hi, hmin⟩ := hn t ht
        have step (v : Finset I) (Q : Finset E) (hQ : enough t v Q) :
            (i ∈ v → ∃ j, enough (t.erase i) v (symmDiff Q (change i j))) ∧
            (i ∉ v → ∀ j, enough (t.erase i) v (symmDiff Q (change i j))) := by
          obtain ⟨F, hf, hfp, hfo, hfc⟩ := hQ
          let U := t.erase i ∩ v
          have hsub : U ⊆ t ∩ v := inter_subset_inter (erase_subset _ _) (Subset.refl _)
          have hf' (j) : F ⊆ symmDiff Q (change i j) := by
            intro e h
            have hn := disjoint_left.mp (hfp i hi) h
            exact mem_symmDiff.mpr (.inl ⟨hf h, fun hx => hn (hch i j hx)⟩)
          have ha' (j) (k) (hk : k ∈ U) (l) : a k l ∉ symmDiff Q (change i j) := by
            have hne := (mem_erase.mp (mem_inter.mp hk).1).1
            have hz : a k l ∈ border g {o k} := by
              have ha : a k l ∈ L k l ∩ border g {o k} := by rw [hroot]; simp
              exact (mem_inter.mp ha).2
            intro hmem
            rcases mem_symmDiff.mp hmem with h | h
            · exact (hfo k (hsub hk)).2 l h.1
            · exact hend k i hne _ (hch i j h.1) hz
          constructor
          · intro hiv
            have hit := mem_inter.mpr ⟨hi, hiv⟩
            have hfull : Connected g ((F ∪ U.biUnion A) ∪ A i) := by
              have hs : t ∩ v = insert i U := by
                ext k
                by_cases h : k = i <;> simp [U, h, hi, hiv]
              rw [hs, biUnion_insert, union_comm (A i), ← union_assoc] at hfc
              exact hfc
            have hzero : (F ∪ U.biUnion A) ∩ border g {o i} = ∅ := by
              rw [← disjoint_iff_inter_eq_empty, disjoint_left]
              intro e he hb
              rcases mem_union.mp he with hf | hu
              · exact disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr (hfo i hit).1) hf hb
              obtain ⟨k, hk, hka⟩ := mem_biUnion.mp hu
              have hki := (mem_erase.mp (mem_inter.mp hk).1).1
              exact hend i k (Ne.symm hki) _ (hwp k (hw k hka)) hb
            obtain ⟨j, hj⟩ := two_legs _ Q (W i) (o i) (m i) (a i) (L i)
              (hfo i hit).2 (hroot i) (hp i) (hd i) (hw i) (hpw i) hzero hfull
            refine ⟨j, F ∪ (W i ∩ symmDiff Q (change i j)),
              union_subset (hf' j) inter_subset_right, ?_, ?_, ?_⟩
            · intro k hk
              obtain ⟨hki, hkt⟩ := mem_erase.mp hk
              exact disjoint_union_left.mpr ⟨hfp k hkt, (hmin k hkt hki).mono_left inter_subset_left⟩
            · intro k hk
              refine ⟨?_, ha' j k hk⟩
              rw [union_inter_distrib_right, (hfo k (hsub hk)).1, empty_union]
              apply disjoint_iff_inter_eq_empty.mp
              have hki := (mem_erase.mp (mem_inter.mp hk).1).1
              exact (disjoint_iff_inter_eq_empty.mpr (hsep k i hki)).mono_left
                (inter_subset_left.trans (hwp i))
            · rw [union_right_comm] at hj
              exact hj
          · intro hiv j
            refine ⟨F, hf' j, fun k hk => hfp k (mem_of_mem_erase hk),
              fun k hk => ⟨(hfo k (hsub hk)).1, ha' j k hk⟩, ?_⟩
            have hs : t.erase i ∩ v = t ∩ v := by
              ext k
              by_cases h : k = i <;> simp [h, hiv]
            rwa [hs]
        have h1 := step u C hC
        have h2 := step uᶜ Cᶜ hD
        have hj : ∃ j, enough (t.erase i) u (symmDiff C (change i j)) ∧
            enough (t.erase i) uᶜ (symmDiff Cᶜ (change i j)) := by
          by_cases h : i ∈ u
          · obtain ⟨j, hj⟩ := h1.1 h
            exact ⟨j, hj, h2.2 (by simpa using h) j⟩
          · obtain ⟨j, hj⟩ := h2.1 (mem_compl.mpr h)
            exact ⟨j, h1.2 h j, hj⟩
        obtain ⟨j, hj, hj'⟩ := hj
        exact ih _ (erase_ssubset hi) _ (step_even _ _ _ _ hpC (hp i) (hd i) j) hj
          (by rw [step_compl]; exact hj')
      · rw [not_nonempty_iff_eq_empty] at ht
        subst t
        obtain ⟨F, hf, _, _, hf'⟩ := hC
        obtain ⟨D, hd, _, _, hd'⟩ := hD
        simp at hf' hd'
        exact ⟨C, connected_mono hf' hf, hpC, connected_mono hd' hd, step_even_compl C he hpC⟩
  refine go univ s Y hy ?_ ?_
  · simp only [enough, univ_inter]
    exact ⟨X, hXY, fun i _ => hx i, fun i hi => ⟨hxo i hi, hA i hi⟩, hr⟩
  · simp only [enough, univ_inter]
    exact ⟨B, hBY, fun i _ => hb i, fun i hi => ⟨hbo i hi, hB i hi⟩, hc⟩

#print axioms priority_legs

end RailBridge.Uniform
