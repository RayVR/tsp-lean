import TerminalSearch.Budget

/-!
# The cost to remove a vertex of degree four
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}

/-- If a prescribed edge joins two parts, a forest of new links can include it. -/
private theorem extend_links (g : E → V × V) (Q T : Finset E) (ht : T ⊆ Q) :
    ∃ B ⊆ Q \ T, (∀ f : V → Bool, Flat g T f → Flat g B f → Flat g Q f) ∧
      B.card + (clusters g Q univ).parts.card ≤ (clusters g T univ).parts.card := by
  suffices h : ∀ n, ∀ T ⊆ Q, (clusters g T univ).parts.card = n →
      ∃ B ⊆ Q \ T, (∀ f : V → Bool, Flat g T f → Flat g B f → Flat g Q f) ∧
        B.card + (clusters g Q univ).parts.card ≤ n from h _ T ht rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D hd hn
    by_cases h : ∀ f : V → Bool, Flat g D f → Flat g Q f
    · exact ⟨∅,empty_subset _,fun f hf _ => h f hf,
        by simpa [← hn] using clusters_mono (g := g) (U := univ) hd⟩
    unfold Flat at h
    push_neg at h
    obtain ⟨f,hf,e,he,hdiff⟩ := h
    have hlt := join_edge (mem_inside.mpr ⟨mem_univ _,mem_univ _⟩)
      (separates_parts (g := g) (Q := D) (f := f) hf hdiff)
    obtain ⟨B,hB,hf',hb⟩ := ih _ (hlt.trans_le hn.le) (insert e D) (insert_subset he hd) rfl
    refine ⟨insert e B,insert_subset (mem_sdiff.mpr ⟨he,fun h => hdiff (hf e h)⟩)
      (hB.trans (sdiff_subset_sdiff Subset.rfl (subset_insert e D))),?_,?_⟩
    · intro φ hp hq
      refine hf' φ ?_ (fun a ha => hq a (mem_insert_of_mem ha))
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hq a (mem_insert_self _ _)
      exact hp a ha
    have := card_insert_le e B
    omega

theorem pivot_links {v : V} {j : E} (hj : j ∈ Q ∩ star g v) :
    ∃ B ⊆ Q ∩ star g v, j ∈ B ∧
      (∀ f : V → Bool, Flat g (Q \ star g v) f → Flat g B f → Flat g Q f) ∧
      B.card + (clusters g Q univ).parts.card ≤ (clusters g (Q \ star g v) univ).parts.card := by
  obtain ⟨hj,hj'⟩ := mem_inter.mp hj
  have hsep : Flat g (Q \ star g v) (fun x => decide (x = v)) := by
    intro a ha
    exact of_not_not fun hd => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,hd⟩)
  have hlt := join_edge (mem_inside.mpr ⟨mem_univ _,mem_univ _⟩)
    (separates_parts hsep (e := j) (mem_filter.mp hj').2)
  obtain ⟨B,hB,hflat,hb⟩ := extend_links g Q (insert j (Q \ star g v))
    (insert_subset hj sdiff_subset)
  refine ⟨insert j B,insert_subset (mem_inter.mpr ⟨hj,hj'⟩) ?_,mem_insert_self _ _,?_,?_⟩
  · intro a ha
    obtain ⟨ha,hna⟩ := mem_sdiff.mp (hB ha)
    exact mem_inter.mpr ⟨ha,of_not_not fun h =>
      hna (mem_insert_of_mem (mem_sdiff.mpr ⟨ha,h⟩))⟩
  · intro f hf hb'
    refine hflat f ?_ (fun a ha => hb' a (mem_insert_of_mem ha))
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hb' a (mem_insert_self _ _)
    exact hf a ha
  have := card_insert_le j B
  omega

#print axioms pivot_links

/-- If three links supply at most two independent connections, one link
and either member of a pair suffice. -/
theorem pivot_pair {v : V} (hs : (Q ∩ star g v).card = 3)
    (hk : (clusters g (Q \ star g v) univ).parts.card ≤ (clusters g Q univ).parts.card + 2) :
    ∃ c ∈ Q ∩ star g v, ∀ a ∈ (Q ∩ star g v).erase c, ∀ f : V → Bool,
      Flat g (Q \ star g v) f → f (g c).1 = f (g c).2 → f (g a).1 = f (g a).2 →
      Flat g Q f := by
  let D := Q ∩ star g v
  have hD : D.card = 3 := hs
  by_cases h : ∀ S ⊆ D, S.card = 2 → ∀ f : V → Bool,
      Flat g (Q \ star g v) f → Flat g S f → Flat g Q f
  · obtain ⟨c,hc⟩ := card_pos.mp (show 0 < D.card by omega)
    refine ⟨c,hc,?_⟩
    intro a ha f hf hfc hfa
    obtain ⟨hac,ha⟩ := mem_erase.mp ha
    refine h {a,c} (insert_subset ha (singleton_subset_iff.mpr hc)) (by simp [hac]) f hf ?_
    simp [Flat,hfa,hfc]
  push_neg at h
  obtain ⟨S,hS,h2,f,hf,hfS,hbad⟩ := h
  obtain ⟨c,hc,hc'⟩ := exists_of_ssubset
    (show S ⊂ D from ⟨hS,fun hle => by have := card_le_card hle; omega⟩)
  have heq : insert c S = D :=
    eq_of_subset_of_card_le (insert_subset hc hS) (by simp [hc',h2,hD])
  refine ⟨c,hc,?_⟩
  intro a ha φ hp hpc hpa
  obtain ⟨hac,ha⟩ := mem_erase.mp ha
  obtain ⟨B,hB,hab,hcB,hb⟩ := pivot_links ha
  have hcb : c ∈ B := by
    refine of_not_not ?_
    intro hn
    apply hbad
    refine hcB f hf ?_
    intro e he
    have heD : e ∈ D := hB he
    rw [← heq] at heD
    exact hfS e ((mem_insert.mp heD).resolve_left (by rintro rfl; contradiction))
  have he : {a,c} = B :=
    eq_of_subset_of_card_le (insert_subset hab (singleton_subset_iff.mpr hcb))
      (by simp only [card_insert_of_not_mem (show a ∉ ({c} : Finset E) by simpa using hac),
        card_singleton]; omega)
  refine hcB φ hp ?_
  rw [← he]
  simp [Flat,hpa,hpc]

#print axioms pivot_pair

variable {v : V}

private theorem pivot_step_mark {M R : Finset E} {q : E}
    (hB : B ⊆ Q \ (Q \ star g v)) (hR : R ⊆ B)
    (hm : M ⊆ star g v) (hm' : M ⊆ P ∪ B) (hs : M.card = 2)
    (hh : ∀ X : Finset E, Even (X ∩ star g v).card → (X ∩ M).Nonempty →
      ∀ f : V → Bool, Flat g X f → Flat g R f → Flat g (Q \ star g v) f → Flat g Q f)
    (hr : ∀ X : Finset E, Even (X ∩ star g v).card →
      ∀ f : V → Bool, Flat g X f → Flat g R f → Flat g {q} f →
        Flat g (Q \ star g v) f → Flat g Q f)
    (hb : B.card + 2 * R.card + searchValue g Q ≤ searchValue g (Q \ star g v) + b) :
    SearchStep g Q (Q \ star g v) {v} P B b := by
  refine ⟨B,R,{(v,M)},hB,Subset.rfl,hR,?_,by simp,?_,hb⟩
  · intro j hj
    obtain rfl := mem_singleton.mp hj
    exact ⟨mem_singleton_self _,hm,hs,hm'⟩
  · intro X he
    have he' := he v (mem_singleton_self v)
    by_cases hx : (X ∩ M).Nonempty
    · refine ⟨∅,by simp [hx],?_⟩
      intro f hX hR _ hT
      exact hh X he' hx f hX hR hT
    · refine ⟨{q},?_,?_⟩
      · rw [card_singleton]
        exact card_pos.mpr ⟨(v,M),mem_filter.mpr ⟨mem_singleton_self _,hx⟩⟩
      intro f hX hR hq' hT
      exact hr X he' f hX hR hq' hT

private theorem flat_at_pivot (h : (clusters g (Q \ star g v) univ).parts.card ≤
    (clusters g Q univ).parts.card + 1) {X : Finset E}
    (hX : (X ∩ (Q ∩ star g v)).Nonempty) (f : V → Bool)
    (hx : Flat g X f) (ht : Flat g (Q \ star g v) f) : Flat g Q f := by
  obtain ⟨j,hj⟩ := hX
  obtain ⟨hjx,hj⟩ := mem_inter.mp hj
  obtain ⟨B,_,hjb,hB,hb⟩ := pivot_links hj
  have he : {j} = B :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hjb) (by rw [card_singleton]; omega)
  exact hB f ht (fun e he' => hx e (by rw [← he] at he'; rwa [mem_singleton.mp he']))

omit [Fintype V] in
private theorem incoming_mark {a j : E} (ha : a ∈ star g v \ Q) (hj : j ∈ Q ∩ star g v)
    (hd : (star g v).card = 4) (hs : (Q ∩ star g v).card = 3)
    {X : Finset E} (he : Even (X ∩ star g v).card) (hm : (X ∩ {a,j}).Nonempty) :
    (X ∩ (Q ∩ star g v)).Nonempty := by
  have has := (mem_sdiff.mp ha).1
  have hna : a ∉ Q ∩ star g v := fun h => (mem_sdiff.mp ha).2 (mem_inter.mp h).1
  have heq : insert a (Q ∩ star g v) = star g v :=
    eq_of_subset_of_card_le (insert_subset has inter_subset_right) (by simp [hna,hs,hd])
  obtain ⟨i,hij⟩ := hm
  obtain ⟨hi,hi'⟩ := mem_inter.mp hij
  rcases mem_insert.mp hi' with rfl|hi'
  · rw [← heq,inter_insert_of_mem hi,card_insert_of_not_mem (show i ∉ X ∩ (Q ∩ star g v)
      from fun h => hna (mem_inter.mp h).2)] at he
    obtain ⟨k,hk⟩ := he
    exact card_pos.mp (by omega)
  rw [mem_singleton.mp hi'] at hi
  exact ⟨j,mem_inter.mpr ⟨hi,hj⟩⟩

/-- One link can be prescribed. A prior link at the higher frequency
pays for the mark when three edges remain. -/
theorem search_pivot (hd : (star g v).card = 4) (J : Finset E) (hj : J ⊆ Q ∩ star g v)
    (hj' : J.card ≤ 1) (h4 : (Q ∩ star g v).card = 4 → 2 ≤ b)
    (h3 : (Q ∩ star g v).card = 3 → b = 0 → ((star g v \ Q) ∩ P).Nonempty) :
    ∃ B : Finset E, J ⊆ B ∧ SearchStep g Q (Q \ star g v) {v} P B b ∧
      ∀ f : V → Bool, Flat g (Q \ star g v) f → Flat g B f → Flat g Q f := by
  have hcount := card_sdiff_add_card_inter Q (star g v)
  have hle := card_le_card (inter_subset_right (s₁ := Q) (s₂ := star g v))
  have hall : ∀ f : V → Bool, Flat g (Q \ star g v) f → Flat g (Q ∩ star g v) f →
      Flat g Q f := by
    intro f ht hc e he
    by_cases h : e ∈ star g v
    · exact hc e (mem_inter.mpr ⟨he,h⟩)
    exact ht e (mem_sdiff.mpr ⟨he,h⟩)
  by_cases hn : (Q ∩ star g v).Nonempty
  case neg =>
    have he : Q \ star g v = Q :=
      eq_of_subset_of_card_le sdiff_subset
        (by rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at hcount; omega)
    rw [not_nonempty_iff_eq_empty.mp hn] at hj
    rw [he]
    exact ⟨∅,hj,(SearchStep.idle g Q P {v}).weaken Subset.rfl Subset.rfl
      Subset.rfl (by omega),fun _ h _ => h⟩
  obtain ⟨j,hjD,hJ⟩ : ∃ j ∈ Q ∩ star g v, J ⊆ {j} := by
    rcases J.eq_empty_or_nonempty with rfl|⟨j,hjJ⟩
    · obtain ⟨j,hjD⟩ := hn
      exact ⟨j,hjD,empty_subset _⟩
    exact ⟨j,hj hjJ,fun i hi => mem_singleton.mpr (card_le_one.mp hj' i hi j hjJ)⟩
  have removed_subset (S : Finset E) (hS : S ⊆ Q ∩ star g v) :
      S ⊆ Q \ (Q \ star g v) := by
    intro e he
    obtain ⟨heQ,heStar⟩ := mem_inter.mp (hS he)
    exact mem_sdiff.mpr ⟨heQ,fun he' ↦ (mem_sdiff.mp he').2 heStar⟩
  obtain ⟨A,hAQ,hjA,hA,hk⟩ := pivot_links hjD
  have ha := card_pos.mpr (show A.Nonempty from ⟨j,hjA⟩)
  by_cases hs : 3 * A.card + searchValue g Q ≤ searchValue g (Q \ star g v) + b
  · refine ⟨A,hJ.trans (singleton_subset_iff.mpr hjA),?_,hA⟩
    refine ⟨A,A,∅,removed_subset A hAQ,Subset.rfl,Subset.rfl,by simp,by simp,?_,by omega⟩
    intro X _
    exact ⟨∅,by simp,fun f _ hr _ ht => hA f ht hr⟩
  unfold searchValue at hs
  by_cases h2 : (clusters g Q univ).parts.card + 2 ≤
      (clusters g (Q \ star g v) univ).parts.card
  · have hsize : (Q ∩ star g v).card = 3 := by omega
    obtain ⟨c,hc,hp⟩ := pivot_pair hsize (by omega)
    refine ⟨Q ∩ star g v,hj,?_,hall⟩
    have hM : ((Q ∩ star g v).erase c).card = 2 := by
      have := card_erase_add_one hc
      omega
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((Q ∩ star g v).erase c).card by omega)
    refine pivot_step_mark (R := {c}) (M := (Q ∩ star g v).erase c) (q := q)
      (removed_subset _ Subset.rfl) (singleton_subset_iff.mpr hc)
      ((erase_subset _ _).trans inter_subset_right)
      ((erase_subset _ _).trans subset_union_right) hM ?_ ?_ ?_
    · intro X _ hm f hx hr ht
      obtain ⟨a,ha⟩ := hm
      exact hp a (mem_inter.mp ha).2 f ht (hr c (mem_singleton_self _)) (hx a (mem_inter.mp ha).1)
    · intro X _ f _ hr hq' ht
      exact hp q hq f ht (hr c (mem_singleton_self _)) (hq' q (mem_singleton_self _))
    · simp only [searchValue,card_singleton]
      omega
  have hlink {X : Finset E} := flat_at_pivot (g := g) (v := v) (Q := Q) (X := X) (by omega)
  by_cases hsmall : (Q ∩ star g v).card ≤ 2 + b
  · obtain ⟨a,ha,hne⟩ := exists_of_ssubset
      (show ({j} : Finset E) ⊂ Q ∩ star g v from
        ⟨singleton_subset_iff.mpr hjD,fun h => by have := card_le_card h; rw [card_singleton] at this; omega⟩)
    have hnaj : a ≠ j := fun h => hne (mem_singleton.mpr h)
    have hp : ({a,j} : Finset E) ⊆ Q ∩ star g v := insert_subset ha (singleton_subset_iff.mpr hjD)
    refine ⟨{a,j},hJ.trans (subset_insert a _),?_,?_⟩
    · refine pivot_step_mark (R := ∅) (M := {a,j}) (q := a)
        (removed_subset _ hp) (empty_subset _) (hp.trans inter_subset_right)
        subset_union_right (by simp [hnaj]) ?_ ?_ ?_
      · intro X _ hm f hx _ ht
        exact hlink (hm.mono (inter_subset_inter Subset.rfl hp)) f hx ht
      · intro X _ f _ _ ha' ht
        exact hlink (X := {a}) ⟨a,mem_inter.mpr ⟨mem_singleton_self a,ha⟩⟩ f ha' ht
      simp only [searchValue,card_empty,card_insert_of_not_mem hne,card_singleton]
      omega
    · intro f ht hf
      exact hlink ⟨a,mem_inter.mpr ⟨mem_insert_self _ _,ha⟩⟩ f hf ht
  have hsize : (Q ∩ star g v).card = 3 := by omega
  obtain ⟨a,ha⟩ := h3 hsize (by omega)
  obtain ⟨ha,hap⟩ := mem_inter.mp ha
  have hnaj : a ≠ j := fun h => (mem_sdiff.mp ha).2 (h.symm ▸ (mem_inter.mp hjD).1)
  refine ⟨{j},hJ,?_,?_⟩
  · refine pivot_step_mark (R := ∅) (M := {a,j}) (q := j)
      (removed_subset _ (singleton_subset_iff.mpr hjD)) (empty_subset _)
      (insert_subset (mem_sdiff.mp ha).1 (singleton_subset_iff.mpr (mem_inter.mp hjD).2))
      (insert_subset (mem_union_left _ hap) subset_union_right) (by simp [hnaj]) ?_ ?_ ?_
    · intro X he hm f hx _ ht
      exact hlink (incoming_mark ha hjD hd hsize he hm) f hx ht
    · intro X _ f _ _ hj' ht
      exact hlink (X := {j}) ⟨j,mem_inter.mpr ⟨mem_singleton_self j,hjD⟩⟩ f hj' ht
    simp only [searchValue,card_singleton,card_empty]
    omega
  intro f ht hf
  exact hlink ⟨j,mem_inter.mpr ⟨mem_singleton_self _,hjD⟩⟩ f hf ht

#print axioms search_pivot

end
end RailBridge.Paired
