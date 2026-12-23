import TerminalSearch.TierStep

/-!
# A single search for all prices with the same level order
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}


variable {r : V} {l : V → ℝ}

omit [Fintype V] [Fintype E] in
private theorem tier_budget_add (w : E → ℝ) {A R A' R' : Finset E}
    (h : Disjoint A A') (hR : R ⊆ A) (hR' : R' ⊆ A') {k : V → ℝ}
    (hw : W ⊆ U) (hwr : r ∉ W)
    (ht : 2 * ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e) ≤ ∑ v ∈ W, k v)
    (hs : 2 * ((∑ e ∈ A', w e) + 2 * ∑ e ∈ R', w e) ≤
      ∑ v ∈ (U \ W).erase r, k v) :
    2 * ((∑ e ∈ A ∪ A', w e) + 2 * ∑ e ∈ R ∪ R', w e) ≤
      ∑ v ∈ U.erase r, k v := by
  have hu : W ∪ (U \ W).erase r = U.erase r := by
    ext x
    by_cases hx : x ∈ W
    · have hne : x ≠ r := fun he => hwr (he ▸ hx)
      simp [hx,hw hx,hne]
    simp [hx]
  have hd : Disjoint W ((U \ W).erase r) :=
    disjoint_left.mpr fun _ hv hh => (mem_sdiff.mp (mem_erase.mp hh).2).2 hv
  rw [sum_union h,sum_union (h.mono hR hR'),← hu,sum_union hd]
  linarith only [ht,hs]

/-- Process high levels first. At the last vertex there are no further edges.
The marks and the two edge sets are independent of the values of the prices. -/
theorem tier_choices (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hmin : ∀ v, l r ≤ l v)
    (hj : ∀ v, Joins g P (univ.filter fun u => l u ≤ l v))
    (hr : r ∈ U) (hdown : ∀ v ∈ U, v ≠ r → ∀ u, l u ≤ l v → u ∈ U) :
    ∃ A R : Finset E, ∃ L : Finset (V × Finset E),
      A ⊆ P ∩ inside g U ∧ R ⊆ A ∧
      (∀ j ∈ L, j.1 ∈ U ∧ j.2 ⊆ star g j.1 ∧ j.2.card = 2 ∧ j.2 ⊆ A) ∧
      (∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i = j) ∧
      (∀ X : Finset E, EvenState g X → (∀ j ∈ L, (X ∩ j.2).Nonempty) →
        ∀ f : V → Bool, Flat g X f → Flat g R f → Flat g (P ∩ inside g U) f) ∧
      ∀ p : V → ℝ, (∀ u v, l u ≤ l v → p u ≤ p v) → (∀ v, 0 ≤ p v) →
        ∀ w : E → ℝ, (∀ e ∈ P, w e ≤ max (p (g e).1) (p (g e).2)) →
        2 * ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e) ≤
          ∑ v ∈ U.erase r, (8 - (earlierDegree g P l v : ℝ)) * p v := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hne : (U.erase r).Nonempty
    case neg =>
      have hu : U.erase r = ∅ := not_nonempty_iff_eq_empty.mp hne
      have hv (v) (hv : v ∈ U) : v = r := by
        by_contra hn
        exact hne ⟨v,mem_erase.mpr ⟨hn,hv⟩⟩
      refine ⟨∅,∅,∅,empty_subset _,Subset.rfl,by simp,by simp,?_,?_⟩
      · intro X _ _ f _ _ e he
        obtain ⟨hx,hy⟩ := mem_inside.mp (mem_inter.mp he).2
        rw [hv _ hx,hv _ hy]
      intro p _ _ w _
      simp [hu]
    obtain ⟨W,hw,hwr,hs,hV,hnext⟩ := highest_tier hr hmin hdown hne
    have hrt := mem_sdiff.mpr ⟨hr,hwr⟩
    have hlt : U \ W ⊂ U := by
      obtain ⟨v,hv⟩ := hw
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hs.1 hv))).2 hv⟩
    obtain ⟨A,R,L,hA,hR,hm,hu,hc,hn⟩ := tier_step hg hl hs
      (joins_lower hr hmin hdown hj) (joins_lower hrt hmin hnext hj)
    obtain ⟨A',R',L',hA',hR',hm',hu',hc',hn'⟩ := ih _ hlt hrt hnext
    have hsub : A ⊆ P ∩ inside g U := hA.trans sdiff_subset
    have hsub' : A' ⊆ P ∩ inside g U := by
      intro e he
      obtain ⟨hp,hU⟩ := mem_inter.mp (hA' he)
      obtain ⟨hx,hy⟩ := mem_inside.mp hU
      exact mem_inter.mpr ⟨hp,mem_inside.mpr ⟨hlt.1 hx,hlt.1 hy⟩⟩
    have hd : Disjoint A A' := disjoint_left.mpr fun _ he he' =>
      (mem_sdiff.mp (hA he)).2 (hA' he')
    refine ⟨A ∪ A',R ∪ R',L ∪ L',union_subset hsub hsub',union_subset_union hR hR',?_,?_,?_,?_⟩
    · intro j hjL
      rcases mem_union.mp hjL with h|h
      · obtain ⟨hj,hv,hk,ha⟩ := hm j h
        exact ⟨hs.1 hj,hv,hk,ha.trans subset_union_left⟩
      obtain ⟨hj,hv,hk,ha⟩ := hm' j h
      exact ⟨hlt.1 hj,hv,hk,ha.trans subset_union_right⟩
    · intro i hi j hjL heq
      rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hjL with k|k
      · exact hu i h j k heq
      · exact ((mem_sdiff.mp (hm' j k).1).2 (heq ▸ (hm i h).1)).elim
      · exact ((mem_sdiff.mp (hm' i h).1).2 (heq.symm ▸ (hm j k).1)).elim
      exact hu' i h j k heq
    · intro X hx hhit f hX hrr
      exact hc X hx (fun j hj => hhit j (mem_union_left _ hj)) f hX
        (fun e he => hrr e (mem_union_left _ he))
        (hc' X hx (fun j hj => hhit j (mem_union_right _ hj)) f hX
          (fun e he => hrr e (mem_union_right _ he)))
    intro p hp hp0 w hw'
    exact tier_budget_add w hd hR hR' hs.1 hwr
      (price_one_tier hw hV hsub hR hn hp hp0 w hw') (hn' p hp hp0 w hw')

#print axioms tier_choices

end
end RailBridge.Paired
