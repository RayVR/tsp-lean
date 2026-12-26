import MatchingCuts.Coverage

/-!
# Orient the five links at a split

A nonconstant direction count gives at least five choices. Two
monochromatic patterns and at most one forbidden trace per child
exclude at most four of them.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

variable {L I : Finset E}

omit [Fintype E] in
private theorem avoid_four (L : Finset E) (k : ℕ) (h : L.card = 5) (hk : 1 ≤ k) (hk' : k ≤ 4)
    (A B D G : Finset E) :
    ∃ I ⊆ L, I.card = k ∧ I ≠ A ∧ I ≠ B ∧ I ≠ D ∧ I ≠ G := by
  have h₁ : 5 ≤ (L.powersetCard k).card := by
    rw [card_powersetCard,h]
    interval_cases k <;> decide
  have h₂ : ({A,B,D,G} : Finset (Finset E)).card ≤ 4 := by
    have := card_insert_le A ({B,D,G} : Finset (Finset E))
    have := card_insert_le B ({D,G} : Finset (Finset E))
    have := card_insert_le D ({G} : Finset (Finset E))
    rw [card_singleton] at this
    omega
  obtain ⟨I,hi,hn⟩ := not_subset.mp
    (show ¬ L.powersetCard k ⊆ {A,B,D,G} from fun h => by have := card_le_card h; omega)
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨I,(mem_powersetCard.mp hi).1,(mem_powersetCard.mp hi).2,hn⟩

theorem Half.links (h : Half g C A) : (border g A \ border g C).card = 5 := by
  have h' := card_inter_add_card_sdiff (border g A) (border g C)
  rw [h.2.1.2.2,show (border g A ∩ border g C).card = 5 from h.2.2] at h'
  omega

theorem Half.external (ha : Half g C A) (hb : Half g C (C \ A)) (h : Protected g z C T) :
    1 ≤ (T ∩ border g A).card ∧ (T ∩ border g A).card ≤ 4 := by
  have hi : T ∩ border g A ⊆ traceOn g C A :=
    fun _ he => mem_inter.mpr ⟨(mem_inter.mp he).2,h.1.1 (mem_inter.mp he).1⟩
  have ht := h.1.2.1
  constructor
  · by_contra! hn
    have hs : T ⊆ border g C \ traceOn g C A := by
      intro e he
      exact mem_sdiff.mpr ⟨h.1.1 he,fun hh =>
        (not_le.mpr hn) (card_pos.mpr ⟨e,mem_inter.mpr ⟨he,(mem_inter.mp hh).1⟩⟩)⟩
    rw [← trace_diff g ha.1.1] at hs
    exact h.2 _ hb (eq_of_subset_of_card_le hs (by rw [ht,hb.2.2]))
  have hle := card_le_card hi
  have hu := ha.2.2
  by_contra! hn
  have h₁ : T ∩ border g A = T := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact h.2 A ha (eq_of_subset_of_card_le (h₁ ▸ hi) (by omega))

theorem Half.external_sum (ha : Half g C A) (h : Mixed g z C T) :
    (T ∩ border g A).card + (T ∩ border g (C \ A)).card = 5 := by
  have hi : T ∩ border g (C \ A) = T \ border g A := by
    ext e
    have h₁ : (g e).1 ∈ A → (g e).1 ∈ C := fun h => ha.1.1 h
    have h₂ : (g e).2 ∈ A → (g e).2 ∈ C := fun h => ha.1.1 h
    have ht : e ∈ T → e ∈ border g C := fun h' => h.1 h'
    simp only [mem_inter,mem_border,mem_sdiff] at ht ⊢
    tauto
  rw [hi,card_inter_add_card_sdiff,h.2.1]

omit [Fintype V] in
theorem link_class (hz : ∀ e, z (g e).1 ≠ z (g e).2) (ha : A ⊆ C)
    {e : E} (he : e ∈ border g A \ border g C) :
    shade g z (C \ A) e = !shade g z A e := by
  obtain ⟨hi,ho⟩ := mem_sdiff.mp he
  simp only [mem_border,not_not] at hi ho
  have hv : (g e).1 ∈ C := by
    by_cases h : (g e).1 ∈ A
    · exact ha h
    exact ho.mpr (ha (show (g e).2 ∈ A by tauto))
  have := hz e
  by_cases h : (g e).1 ∈ A <;> simp [shade,h,hv] <;>
    cases ha' : z (g e).1 <;> cases hb' : z (g e).2 <;> simp_all

omit [Fintype V] in
theorem along_links (g : E → V × V) (hT : T ⊆ border g C)
    {e : E} (he : e ∈ border g A \ border g C) :
    e ∈ T ∩ border g A ∪ I ↔ e ∈ I := by
  have hh : e ∉ T := fun h => (mem_sdiff.mp he).2 (hT h)
  simp [hh]

private theorem avoid_trace (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g)
    (ha : Major g A) (ht : T ⊆ border g C) (hp : 1 ≤ (T ∩ border g A).card) :
    ∃ J : Finset E, ∀ I ⊆ border g A \ border g C, I ≠ J →
      ∀ X, Half g A X → T ∩ border g A ∪ I ≠ traceOn g A X := by
  by_cases h : ∃ X, Half g A X ∧ T ∩ border g A ⊆ traceOn g A X
  · obtain ⟨X,hx,hs⟩ := h
    refine ⟨traceOn g A X \ border g C,?_⟩
    intro I hi hne Y hy he
    have he' : traceOn g A Y = traceOn g A X := by
      rcases hx.unique hy hl hw hm ha with h|h
      · exact h
      obtain ⟨e,hv⟩ := card_pos.mp hp
      have hh := mem_union_left I hv
      rw [he,h] at hh
      exact ((mem_sdiff.mp hh).2 (hs hv)).elim
    apply hne
    rw [← he',← he]
    ext e
    have hc : e ∈ T → e ∈ border g C := fun h => ht h
    have hn : e ∈ I → e ∉ border g C := fun h => (mem_sdiff.mp (hi h)).2
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  exact ⟨∅,fun _ _ _ X hx he => h ⟨X,hx,he ▸ subset_union_left⟩⟩

omit [Fintype V] in
private theorem good_links {z : V → Bool}
    (ht : T ⊆ border g C) (ha : I ⊆ border g A \ border g C)
    (hcard : (T ∩ border g A).card + I.card = 5)
    (hm : ∀ b : Bool, I ≠ (border g A \ border g C).filter (fun e => shade g z A e = b)) :
    Mixed g z A (T ∩ border g A ∪ I) := by
  have hd : Disjoint (T ∩ border g A) I :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ha h')).2 (ht (mem_inter.mp h).1)
  refine ⟨union_subset inter_subset_right (ha.trans sdiff_subset),
    by rw [card_union_of_disjoint hd,hcard],?_⟩
  intro b hb
  apply hm b
  ext e
  by_cases he : e ∈ border g A \ border g C
  · rw [← along_links (I := I) g ht he,hb]
    simp only [ports,mem_filter,he,(mem_sdiff.mp he).1,true_and]
  exact iff_of_false (fun h => he (ha h)) (fun h => he (mem_filter.mp h).1)

theorem five_choices (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g)
    (hc : Major g C) (ha : Half g C A) (ht : Protected g z C T) :
    ∃ I ⊆ border g A \ border g C,
      Protected g z A (T ∩ border g A ∪ I) ∧
      Protected g z (C \ A) (T ∩ border g (C \ A) ∪ ((border g A \ border g C) \ I)) ∧
      ∀ b : Bool, I ≠ (border g A \ border g C).filter (fun e => shade g z A e = b) := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  have hb := ha.other hl hw hm hc
  obtain ⟨h₁,h₂⟩ := ha.external hb ht
  have hsum := ha.external_sum ht.1
  have hp : 1 ≤ (T ∩ border g (C \ A)).card := by omega
  obtain ⟨J,hJ⟩ := avoid_trace hl hw hm ha.2.1 ht.1.1 h₁
  obtain ⟨K,hK⟩ := avoid_trace hl hw hm hb.2.1 ht.1.1 hp
  let L := border g A \ border g C
  have hL : L.card = 5 := ha.links
  let k := (T ∩ border g (C \ A)).card
  have hk : k ≤ 4 := by unfold k; omega
  obtain ⟨I,hi,hk',hf,ht',hj,hh⟩ := avoid_four L k hL hp hk
    (L.filter fun e => shade g z A e = false) (L.filter fun e => shade g z A e = true) J (L \ K)
  have heq : border g (C \ A) \ border g C = L := inner_edges g ha.1.1
  have hb' : L \ I ⊆ border g (C \ A) \ border g C := by rw [heq]; exact sdiff_subset
  have hnew : L \ I ≠ K := by
    intro h
    apply hh
    rw [← h]
    ext e
    simp only [mem_sdiff]
    have : e ∈ I → e ∈ L := fun h => hi h
    tauto
  have hg (b : Bool) : I ≠ L.filter (fun e => shade g z A e = b) := by
    cases b
    · exact hf
    exact ht'
  have hg' (b : Bool) : L \ I ≠
      (border g (C \ A) \ border g C).filter (fun e => shade g z (C \ A) e = b) := by
    rw [heq]
    intro h
    apply hg b
    ext e
    by_cases he : e ∈ L
    · have hj' := Finset.ext_iff.mp h e
      rw [mem_sdiff,mem_filter,link_class hz ha.1.1 he] at hj'
      rw [mem_filter]
      simp only [he,true_and] at hj' ⊢
      generalize shade g z A e = c at hj' ⊢
      cases c <;> cases b <;> simp at hj' ⊢ <;> tauto
    exact iff_of_false (fun h => he (hi h)) (fun h => he (mem_filter.mp h).1)
  have h₃ : I.card = (T ∩ border g (C \ A)).card := hk'
  have h₄ := card_sdiff_add_card_eq_card hi
  exact ⟨I,hi,⟨good_links ht.1.1 hi (by omega) hg,hJ I hi hj⟩,
    ⟨good_links (I := L \ I) ht.1.1 hb' (by omega) hg',hK _ hb' hnew⟩,hg⟩

#print axioms five_choices

end
end RailBridge.Paired.Ten
