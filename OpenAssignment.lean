import GridCover

/-!
# Open a partial assignment into paths

Each selected vertex has one successor. Distinct selected vertices
have distinct successors. If each nonempty closed set has s or
more vertices, one deletion per cycle costs at most one arc per s vertices.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

variable {V : Type} [DecidableEq V] {P : Finset V} {f : V → V} {s : ℕ}

/-- Remove one point from each minimal nonempty closed set.
This statement also applies to a map without injectivity. -/
theorem open_cycles (hc : ∀ T ⊆ P, T.Nonempty → (∀ v ∈ T, f v ∈ T) → s ≤ T.card) :
    ∃ Q ⊆ P, (P.card - Q.card)*s ≤ P.card ∧
      ∀ T ⊆ Q, (∀ v ∈ T, f v ∈ T) → T = ∅ := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    classical
    let C := P.powerset.filter fun T => T.Nonempty ∧ ∀ v ∈ T, f v ∈ T
    by_cases hn : C.Nonempty
    · obtain ⟨T,ht,hmin⟩ := exists_min_image C Finset.card hn
      obtain ⟨hs,hT,hf⟩ := mem_filter.mp ht
      have hsub := mem_powerset.mp hs
      have hsize := hc T hsub hT hf
      obtain ⟨v,hv⟩ := hT
      have hss : P \ T ⊂ P :=
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hsub hv))).2 hv⟩
      obtain ⟨Q,hQ,hq,hfree⟩ := ih _ hss
        (fun U hu => hc U (hu.trans sdiff_subset))
      have hd : Disjoint Q (T.erase v) := by
        exact disjoint_left.mpr fun i hi ht => (mem_sdiff.mp (hQ hi)).2 (mem_erase.mp ht).2
      have hqp := hQ.trans sdiff_subset
      refine ⟨Q ∪ T.erase v,union_subset hqp ((erase_subset _ _).trans hsub),?_,?_⟩
      · rw [card_union_of_disjoint hd,card_erase_of_mem hv]
        have hcard := card_sdiff_add_card_eq_card hsub
        have hle := card_le_card hQ
        have he : P.card - (Q.card + (T.card-1)) = (P \ T).card - Q.card + 1 := by
          have := card_pos.mpr (show T.Nonempty from ⟨v,hv⟩)
          omega
        rw [he,add_mul,one_mul]
        omega
      intro U hu hfu
      have hu' : U ⊆ Q := by
        intro i hi
        apply Classical.byContradiction
        intro hiq
        have hit := (mem_union.mp (hu hi)).resolve_left hiq
        have hmem : U ∩ T ∈ C := by
          exact mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_right.trans hsub),
            ⟨i,mem_inter.mpr ⟨hi,(mem_erase.mp hit).2⟩⟩,fun j hj =>
              mem_inter.mpr ⟨hfu j (mem_inter.mp hj).1,hf j (mem_inter.mp hj).2⟩⟩
        have he : U ∩ T = T := eq_of_subset_of_card_le inter_subset_right (hmin _ hmem)
        have hvi : v ∈ U ∩ T := he.symm ▸ hv
        rcases mem_union.mp (hu (mem_inter.mp hvi).1) with h|h
        · exact (mem_sdiff.mp (hQ h)).2 hv
        exact (mem_erase.mp h).1 rfl
      exact hfree U hu' hfu
    refine ⟨P,Subset.rfl,by simp,?_⟩
    intro T ht hf
    exact not_nonempty_iff_eq_empty.mp fun h => hn ⟨T,
      mem_filter.mpr ⟨mem_powerset.mpr ht,h,hf⟩⟩

/-- A finite acyclic partial successor map leaves some vertex without a predecessor. -/
theorem first_vertex {U : Finset V} (hU : U.Nonempty)
    (hsub : P ⊆ U) (hfree : ∀ T ⊆ P, (∀ i ∈ T, f i ∈ T) → T = ∅) :
    ∃ v ∈ U, ∀ i ∈ P, f i ≠ v := by
  by_contra! hn
  have hc : U ⊆ P.image f := fun v hv => mem_image.mpr (hn v hv)
  have hi : P.image f = U := (eq_of_subset_of_card_le hc
    (card_image_le.trans (card_le_card hsub))).symm
  have he : P = U := eq_of_subset_of_card_le hsub ((card_le_card hc).trans card_image_le)
  exact hU.ne_empty (hfree U he.ge (fun i h => hi ▸ mem_image_of_mem f (he.ge h)))

#print axioms open_cycles

/-- Start at a vertex without a predecessor. A step of cost c replaces
one path start of price B. The difference is the reward for the step. -/
private theorem start_paths (c : V → V → ℝ) (B : ℝ)
    {U : Finset V} {a : V} (ha : a ∈ U) (hn : ∀ v ∈ P, f v ≠ a)
    (hsub : P ⊆ U) (hto : ∀ v ∈ P, f v ∈ U) (hi : Set.InjOn f P)
    (hfree : ∀ T ⊆ P, (∀ v ∈ T, f v ∈ T) → T = ∅) :
    ∃ (l : List V) (L : List (List V)),
      (∀ v ∈ U, v ∈ a :: l ++ L.flatten) ∧
      listCost c (a::l) + (L.map (listCost c)).sum + ((L.length : ℝ) + 1) * B +
        (∑ v ∈ P, (B - c v (f v))) = U.card * B := by
  induction U using Finset.strongInductionOn generalizing P a with
  | _ U ih =>
    have hsmall : P.erase a ⊆ U.erase a := erase_subset_erase a hsub
    have him (v) (h : v ∈ P) : f v ∈ U.erase a := mem_erase.mpr ⟨hn v h,hto v h⟩
    have hcard : (U.card : ℝ) = ((U.erase a).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one ha).symm
    by_cases h : a ∈ P
    · have hpred (v) (hv : v ∈ P.erase a) : f v ≠ f a :=
        fun he => (mem_erase.mp hv).1 (hi (mem_erase.mp hv).2 h he)
      have hsub' := erase_subset a P
      obtain ⟨l,L,hc,hcost⟩ := ih _ (erase_ssubset ha) (him a h) hpred hsmall
        (fun v hv => him v (hsub' hv)) (hi.mono hsub')
        (fun T hT => hfree T (hT.trans hsub'))
      refine ⟨f a::l,L,?_,?_⟩
      · intro v hv
        by_cases he : v = a
        · subst v; simp
        exact List.mem_cons_of_mem _ (hc _ (mem_erase.mpr ⟨he,hv⟩))
      rw [listCost,hcard,← sum_erase_add _ _ h]
      linarith
    have hp : P ⊆ U.erase a := by rwa [erase_eq_of_not_mem h] at hsmall
    rcases (U.erase a).eq_empty_or_nonempty with he|he
    · rw [he] at hp hcard
      have hu : ∀ v ∈ U, v = a := by
        intro v hv
        apply Classical.byContradiction
        intro hne
        have : v ∈ U.erase a := mem_erase.mpr ⟨hne,hv⟩
        simp [he] at this
      exact ⟨[],[],by simpa using hu,by simp [listCost,subset_empty.mp hp,hcard]⟩
    obtain ⟨b,hb,hb'⟩ := first_vertex he hp hfree
    obtain ⟨l,L,hc,hcost⟩ := ih _ (erase_ssubset ha) hb hb' hp him hi hfree
    refine ⟨[],(b::l)::L,?_,?_⟩
    · intro v hv
      by_cases he : v = a
      · subst v; simp
      exact List.mem_cons_of_mem _ (hc _ (mem_erase.mpr ⟨he,hv⟩))
    simp only [listCost,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one,hcard]
    linarith

/-- Acyclic assignments pay for a path cover without loss. -/
theorem assignment_paths [Fintype V] [Nonempty V] (c : V → V → ℝ) (B : ℝ)
    (hi : Set.InjOn f P) (hfree : ∀ T ⊆ P, (∀ v ∈ T, f v ∈ T) → T = ∅) :
    ∃ L : List (List V), (∀ v, v ∈ L.flatten) ∧
      (L.map (listCost c)).sum + L.length * B + (∑ v ∈ P, (B - c v (f v))) =
        Fintype.card V * B := by
  obtain ⟨a,ha,hn⟩ := first_vertex univ_nonempty (subset_univ _) hfree
  obtain ⟨l,L,hc,hcost⟩ := start_paths c B ha hn (subset_univ _) (fun _ _ => mem_univ _) hi hfree
  refine ⟨(a::l)::L,fun v => hc v (mem_univ _),?_⟩
  simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,card_univ]
    using hcost

#print axioms assignment_paths

end
end RailBridge.Layers
