import TerminalSearch.Budget

/-!
# Edge counts and search costs on separate components
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}

/-- All links that touch a vertex of U, with loops excluded. -/
def contacts (g : E → V × V) (U : Finset V) : Finset E :=
  U.biUnion (star g)

variable {e : E} {v : V} {C D' : Finset V}

omit [Fintype V] [DecidableEq E] in
theorem star_ends : e ∈ star g v ↔
    (g e).1 ≠ (g e).2 ∧ ((g e).1 = v ∨ (g e).2 = v) := by
  simp only [star,mem_filter,mem_univ,true_and]
  by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v <;> simp [h1,h2]
  exact Ne.symm h2

omit [Fintype V] in
theorem mem_contacts : e ∈ contacts g U ↔
    (g e).1 ≠ (g e).2 ∧ ((g e).1 ∈ U ∨ (g e).2 ∈ U) := by
  rw [contacts,mem_biUnion]
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨hne,h|h⟩ := star_ends.mp he
    · exact ⟨hne,Or.inl (h.symm ▸ hi)⟩
    · exact ⟨hne,Or.inr (h.symm ▸ hi)⟩
  rintro ⟨hne,h|h⟩
  · exact ⟨_,h,star_ends.mpr ⟨hne,Or.inl rfl⟩⟩
  · exact ⟨_,h,star_ends.mpr ⟨hne,Or.inr rfl⟩⟩

omit [Fintype V] in
theorem border_contacts (g : E → V × V) (U : Finset V) :
    border g U ⊆ contacts g U := by
  intro e he
  rw [mem_contacts]
  rw [mem_border] at he
  exact ⟨fun h => he (by rw [h]),by tauto⟩

omit [Fintype V] in
theorem contacts_union (g : E → V × V) (U W : Finset V) :
    contacts g (U ∪ W) = contacts g U ∪ contacts g W := by
  ext e
  simp only [mem_union,mem_contacts]
  tauto

omit [Fintype V] in
theorem contacts_pivot (g : E → V × V) (U : Finset V) (hv : v ∈ U) :
    star g v ∪ contacts g (U.erase v) = contacts g U := by
  have he : ({v} : Finset V) ∪ U.erase v = U := by
    ext x
    by_cases hx : x = v <;> simp [hx,hv]
  have hm := contacts_union g {v} (U.erase v)
  rw [he] at hm
  simpa [contacts] using hm.symm

omit [Fintype V] in
theorem contacts_disjoint (hC : C ∈ (clusters g Q U).parts)
    (hD : D' ∈ (clusters g Q U).parts) (hne : C ≠ D') :
    Disjoint (Q ∩ contacts g C) (Q ∩ contacts g D') := by
  have hd : Disjoint C D' := (clusters g Q U).disjoint hC hD hne
  obtain ⟨_,hu,_,hdc⟩ := mem_clusters.mp hC
  have hv := (mem_clusters.mp hD).2.1
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨haq,hac⟩ := mem_inter.mp ha
  have had := (mem_inter.mp hb).2
  rw [mem_contacts] at hac had
  refine disjoint_left.mp hdc haq (mem_across.mpr ?_)
  rcases hac.2 with h|h <;> rcases had.2 with k|k
  · exact (disjoint_left.mp hd h k).elim
  · exact ⟨hu h,hv k,fun heq => disjoint_left.mp hd (heq.mp h) k⟩
  · exact ⟨hv k,hu h,fun heq => disjoint_left.mp hd (heq.mpr h) k⟩
  exact (disjoint_left.mp hd h k).elim

omit [Fintype V] in
theorem part_border (hC : C ∈ (clusters g Q U).parts) :
    Q ∩ border g C ⊆ Q ∩ border g U := by
  obtain ⟨_,hu,_,hd⟩ := mem_clusters.mp hC
  intro a ha
  obtain ⟨haq,hac⟩ := mem_inter.mp ha
  refine mem_inter.mpr ⟨haq,?_⟩
  have hn : a ∉ across g U C := disjoint_left.mp hd haq
  rw [mem_border] at hac ⊢
  simp only [mem_across] at hn
  intro he
  by_cases h : (g a).1 ∈ C
  · exact hn ⟨hu h,he.mp (hu h),hac⟩
  have h' : (g a).2 ∈ C := by tauto
  exact hn ⟨he.mpr (hu h'),hu h',hac⟩

omit [Fintype V] in
theorem sum_part_border (g : E → V × V) (Q : Finset E) (U : Finset V) :
    (∑ C ∈ (clusters g Q U).parts, (Q ∩ border g C).card) ≤ (Q ∩ border g U).card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun _ hc => part_border hc)
  intro C hc D hd hne
  exact (contacts_disjoint hc hd hne).mono
    (inter_subset_inter Subset.rfl (border_contacts _ _))
    (inter_subset_inter Subset.rfl (border_contacts _ _))

#print axioms sum_part_border

omit [Fintype V] in
theorem after_pivot (g : E → V × V) (v : V) (Q : Finset E) (U : Finset V) :
    (Q \ star g v) ∩ border g (U.erase v) ⊆ (Q ∩ border g U) \ star g v := by
  intro a ha
  obtain ⟨h,h'⟩ := mem_inter.mp ha
  obtain ⟨haq,han⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨haq,?_⟩,han⟩
  rw [mem_border]
  simp only [mem_border,mem_erase] at h'
  intro he
  apply h'
  have hh : (g a).1 = v ↔ (g a).2 = v := by
    simpa [star] using han
  tauto

omit [Fintype V] in
theorem pivot_contact (hj : Joins g Q U) (hv : v ∈ U)
    (hC : C ∈ (clusters g (Q \ star g v) (U.erase v)).parts) :
    ∃ a ∈ Q ∩ star g v, a ∈ border g C := by
  obtain ⟨hne,hsub,_,_⟩ := mem_clusters.mp hC
  have hss : C ⊂ U := ⟨hsub.trans (erase_subset _ _),fun h =>
    (not_mem_erase v U) (hsub (h hv))⟩
  obtain ⟨a,ha,hac⟩ := not_disjoint_iff.mp (joins_iff_cut.mp hj C hne hss)
  obtain ⟨hai,hab⟩ := mem_inter.mp hac
  refine ⟨a,mem_inter.mpr ⟨ha,?_⟩,hab⟩
  refine of_not_not ?_
  intro hn
  have h' := part_border hC (mem_inter.mpr ⟨mem_sdiff.mpr ⟨ha,hn⟩,hab⟩)
  have h := (mem_inter.mp (mem_sdiff.mp (after_pivot g v Q U h')).1).2
  exact mem_border.mp h (iff_of_true (mem_inside.mp hai).1 (mem_inside.mp hai).2)

omit [Fintype V] in
theorem high_contact (hj : Joins g Q U) (hv : v ∈ U)
    (hC : C ∈ (clusters g (Q \ star g v) (U.erase v)).parts)
    (hn : ((Q \ star g v) ∩ border g C).card = 0)
    (hf : ∀ f : V → Bool, Flat g (Q \ star g v) f → Flat g B f → Flat g Q f) :
    ((border g C \ (Q \ star g v)) ∩ (P ∪ B)).Nonempty := by
  let f := fun x => decide (x ∈ C)
  have hh : Flat g (Q \ star g v) f := by
    intro a ha
    have ha' : a ∉ border g C := fun h =>
      not_mem_empty a (card_eq_zero.mp hn ▸ (show a ∈ (Q \ star g v) ∩ border g C
        from mem_inter.mpr ⟨ha,h⟩))
    simpa [f] using not_not.mp (show ¬¬((g a).1 ∈ C ↔ (g a).2 ∈ C)
      from fun h => ha' (mem_border.mpr h))
  have hnb : ¬ Flat g B f := by
    intro hb
    obtain ⟨a,ha,hac⟩ := pivot_contact hj hv hC
    exact mem_border.mp hac (by simpa [f] using hf f hh hb a (mem_inter.mp ha).1)
  unfold Flat at hnb
  push_neg at hnb
  obtain ⟨a,ha,hne⟩ := hnb
  exact ⟨a,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_border.mpr (by simpa [f] using hne),
    fun h => hne (hh _ h)⟩,mem_union_right _ ha⟩⟩

#print axioms high_contact

omit [Fintype V] in
theorem border_agree (h : T ⊆ Q) (hs : Q ∩ contacts g U ⊆ T) :
    T ∩ border g U = Q ∩ border g U :=
  Subset.antisymm (inter_subset_inter h Subset.rfl)
    (subset_inter (fun _ he => hs (inter_subset_inter Subset.rfl (border_contacts _ _) he))
      inter_subset_right)

omit [Fintype V] in
theorem joins_agree (hj : Joins g Q U) (hs : Q ∩ contacts g U ⊆ T) :
    Joins g T U := by
  intro i hi j hj' f hf
  apply hj i hi j hj' f
  intro e he
  obtain ⟨he,hU⟩ := mem_inter.mp he
  by_cases hne : (g e).1 = (g e).2
  · exact congrArg f hne
  have hC := mem_contacts.mpr ⟨hne,Or.inl (mem_inside.mp hU).1⟩
  exact hf e (mem_inter.mpr ⟨hs (mem_inter.mpr ⟨he,hC⟩),hU⟩)

/-- The search in one component changes no link at any other component. -/
theorem search_parts (t : Finset V → ℕ)
    (hp : ∀ C ∈ (clusters g Q U).parts, ∀ T ⊆ Q, Q ∩ contacts g C ⊆ T →
      SearchStep g T (T \ contacts g C) C P ∅ (t C)) :
    SearchStep g Q (Q \ contacts g U) U P ∅ (∑ C ∈ (clusters g Q U).parts, t C) := by
  have h : ∀ L ⊆ (clusters g Q U).parts,
      SearchStep g Q (Q \ contacts g (L.biUnion id)) (L.biUnion id) P ∅ (∑ C ∈ L, t C) := by
    intro L
    induction L using Finset.induction_on with
    | empty =>
      intro _
      simpa [contacts] using SearchStep.idle g Q P ∅
    | @insert C L hc ih =>
      intro hL
      obtain ⟨hC,hL⟩ := insert_subset_iff.mp hL
      let W := L.biUnion id
      have hd : Disjoint W C := by
        intro A ha hb i hi
        obtain ⟨D,hD,hiD⟩ := mem_biUnion.mp (ha hi)
        exact (disjoint_left.mp ((clusters g Q U).disjoint (hL hD) hC
          (fun h => hc (h ▸ hD))) hiD (hb hi)).elim
      have hsub : Q ∩ contacts g C ⊆ Q \ contacts g W := by
        intro a ha
        refine mem_sdiff.mpr ⟨(mem_inter.mp ha).1,?_⟩
        intro hw
        obtain ⟨v,hv,hav⟩ := mem_biUnion.mp hw
        obtain ⟨D,hD,hvD⟩ := mem_biUnion.mp hv
        exact disjoint_left.mp (contacts_disjoint hC (hL hD) (fun h => hc (h.symm ▸ hD)))
          ha (mem_inter.mpr ⟨(mem_inter.mp ha).1,mem_biUnion.mpr ⟨v,hvD,hav⟩⟩)
      have hs := hp C hC _ sdiff_subset hsub
      have hk := (ih hL).compose
        (by simpa only [union_empty] using hs : SearchStep g (Q \ contacts g W)
          ((Q \ contacts g W) \ contacts g C) C (P ∪ ∅) ∅ (t C))
        sdiff_subset sdiff_subset hd
      rw [biUnion_insert,sum_insert hc]
      change SearchStep g Q (Q \ contacts g (C ∪ W)) (C ∪ W) P ∅ (t C + ∑ D ∈ L, t D)
      rw [sdiff_sdiff_left] at hk
      rw [union_comm C W,contacts_union,Nat.add_comm]
      exact hk
  simpa only [(clusters g Q U).biUnion_parts] using h _ Subset.rfl

#print axioms search_parts

omit [Fintype V] in
theorem contact_ends (g : E → V × V) (U : Finset V) (e : E) :
    (∑ v ∈ U, if e ∈ star g v then 1 else 0 : ℕ) +
      (if e ∈ border g U then 1 else 0) = 2 * (if e ∈ contacts g U then 1 else 0) := by
  by_cases he : (g e).1 = (g e).2
  · simp [star_ends,mem_contacts,he]
  have h (v : V) : (if e ∈ star g v then 1 else 0 : ℕ) =
      (if (g e).1 = v then 1 else 0) + (if (g e).2 = v then 1 else 0) := by
    simp only [star_ends]
    by_cases hv : (g e).1 = v
    · subst v
      simp [he,Ne.symm he]
    simp [he,hv]
  simp_rw [h]
  rw [sum_add_distrib]
  by_cases h1 : (g e).1 ∈ U <;> by_cases h2 : (g e).2 ∈ U <;>
    simp [mem_contacts,he,h1,h2]

#print axioms contact_ends

omit [Fintype V] in
theorem quartic_contacts (g : E → V × V) (U : Finset V)
    (hU : ∀ v ∈ U, (star g v).card = 4) :
    4 * U.card + (border g U).card = 2 * (contacts g U).card := by
  have h := sum_congr (s₁ := univ) rfl fun e _ => contact_ends g U e
  rw [sum_add_distrib,← mul_sum,sum_comm] at h
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at h
  rwa [sum_congr rfl hU,sum_const,smul_eq_mul,Nat.mul_comm U.card] at h

omit [Fintype V] in
theorem quartic_border_even (g : E → V × V) (U : Finset V)
    (hU : ∀ v ∈ U, (star g v).card = 4) : Even (border g U).card := by
  have h := quartic_contacts g U hU
  exact ⟨(contacts g U).card - 2 * U.card,by omega⟩

#print axioms quartic_border_even

end
end RailBridge.Paired
