import TerminalSearch.Contacts
import TerminalSearch.Links

/-!
# A search on all interior components with one allowance per pair of terminal links
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}

/-- Two links to terminals supply one unit. A high link from an earlier
step reduces the allowance by one unit, down to a minimum of zero. -/
def allowance (g : E → V × V) (Q P : Finset E) (U : Finset V) : ℕ :=
  (Q ∩ border g U).card / 2 - if ((border g U \ Q) ∩ P).Nonempty then 1 else 0

omit [Fintype V] in
theorem allowance_le (g : E → V × V) (Q P : Finset E) (U : Finset V) :
    2 * allowance g Q P U ≤ (Q ∩ border g U).card := by
  unfold allowance
  omega

omit [Fintype V] in
theorem allowance_mono (h : T ⊆ Q) (hs : Q ∩ contacts g U ⊆ T) :
    allowance g T P U ≤ allowance g Q P U := by
  unfold allowance
  rw [border_agree h hs]
  have he : ((border g U \ Q) ∩ P).Nonempty → ((border g U \ T) ∩ P).Nonempty :=
    fun ha => ha.mono (inter_subset_inter (sdiff_subset_sdiff Subset.rfl h) Subset.rfl)
  split_ifs <;> first | omega | tauto

omit [Fintype V] in
private theorem previous_link {v : V} {a : E} (ha : a ∈ star g v) (hn : a ∉ Q)
    (hd : (star g v).card = 4) : (Q ∩ star g v).card < 4 := by
  rw [← hd]
  exact card_lt_card ⟨inter_subset_right,fun h => hn (mem_inter.mp (h ha)).1⟩

omit [Fintype V] in
theorem choose_pivot (hd : ∀ v ∈ U, (star g v).card = 4)
    (he : 4 ≤ (border g U).card) (hp : Even (border g U).card)
    (h1 : (Q ∩ border g U).card ≠ 1)
    (h0 : (Q ∩ border g U).card = 0 → ((border g U \ Q) ∩ P).Nonempty) :
    ∃ v ∈ U, ∃ d : ℕ,
      ((Q ∩ star g v).card = 4 → 2 ≤ d) ∧
      ((Q ∩ star g v).card = 3 → d = 0 → ((star g v \ Q) ∩ P).Nonempty) ∧
      d + (((Q \ star g v) ∩ border g (U.erase v)).card / 2 - 1) ≤ allowance g Q P U := by
  have hm (v : V) : ((Q \ star g v) ∩ border g (U.erase v)).card ≤
      (Q ∩ border g U).card := card_le_card ((after_pivot _ _ _ _).trans sdiff_subset)
  by_cases h : ((border g U \ Q) ∩ P).Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨hb,haP⟩ := mem_inter.mp ha
    obtain ⟨hab,han⟩ := mem_sdiff.mp hb
    obtain ⟨v,hv,hav⟩ := mem_biUnion.mp (border_contacts g U hab)
    exact ⟨v,hv,0,fun heq => ((previous_link hav han (hd v hv)).ne heq).elim,
      fun _ _ => ⟨a,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hav,han⟩,haP⟩⟩,by
        have := hm v
        unfold allowance
        split_ifs <;> omega⟩
  have hn : (Q ∩ border g U).card ≠ 0 := fun heq => h (h0 heq)
  unfold allowance
  rw [if_neg h]
  by_cases h' : (border g U \ Q).Nonempty
  · obtain ⟨a,ha⟩ := h'
    obtain ⟨hab,han⟩ := mem_sdiff.mp ha
    obtain ⟨v,hv,hav⟩ := mem_biUnion.mp (border_contacts g U hab)
    exact ⟨v,hv,1,fun heq => ((previous_link hav han (hd v hv)).ne heq).elim,
      fun _ heq => by contradiction,by have := hm v; omega⟩
  have hfull : Q ∩ border g U = border g U :=
    inter_eq_right.mpr (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h'))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Q ∩ border g U).card by omega)
  obtain ⟨v,hv,hav⟩ := mem_biUnion.mp (border_contacts g U (mem_inter.mp ha).2)
  have hlt : ((Q \ star g v) ∩ border g (U.erase v)).card < (Q ∩ border g U).card :=
    card_lt_card ⟨(after_pivot _ _ _ _).trans sdiff_subset,fun hsub =>
      (mem_sdiff.mp (after_pivot _ _ _ _ (hsub ha))).2 hav⟩
  obtain ⟨k,hk⟩ := hp
  exact ⟨v,hv,2,fun _ => le_rfl,fun _ heq => by contradiction,by rw [hfull] at hlt ⊢; omega⟩

#print axioms choose_pivot

omit [Fintype V] in
theorem sum_allowance (g : E → V × V) (Q P : Finset E) (L : Finset (Finset V)) :
    2 * (∑ C ∈ L, allowance g Q P C) ≤ (∑ C ∈ L, (Q ∩ border g C).card) := by
  rw [mul_sum]
  exact sum_le_sum fun C _ => allowance_le g Q P C

omit [Fintype V] in
private theorem save_one {C : Finset V} (hc : C ∈ (clusters g Q U).parts)
    (he : 2 ≤ (Q ∩ border g C).card) (hh : ((border g C \ Q) ∩ P).Nonempty) :
    (∑ W ∈ (clusters g Q U).parts, allowance g Q P W) ≤ (Q ∩ border g U).card / 2 - 1 := by
  have hs := sum_part_border g Q U
  have h := sum_allowance g Q P ((clusters g Q U).parts.erase C)
  have hc' : 2 * allowance g Q P C + 2 ≤ (Q ∩ border g C).card := by
    unfold allowance
    rw [if_pos hh]
    omega
  rw [← sum_erase_add _ _ hc] at hs ⊢
  omega

omit [Fintype V] in
/-- One prescribed link saves one unit if a component has at least two terminal links.
Otherwise each component costs zero. -/
theorem prescribe_link {v : V} (hj : Joins g Q U) (hv : v ∈ U) (P : Finset E) :
    ∃ J ⊆ Q ∩ star g v, J.card ≤ 1 ∧ ∀ B : Finset E, J ⊆ B →
      (∑ C ∈ (clusters g (Q \ star g v) (U.erase v)).parts,
          allowance g (Q \ star g v) (P ∪ B) C) ≤
      ((Q \ star g v) ∩ border g (U.erase v)).card / 2 - 1 := by
  by_cases h : ∃ C ∈ (clusters g (Q \ star g v) (U.erase v)).parts,
      2 ≤ ((Q \ star g v) ∩ border g C).card
  · obtain ⟨C,hC,he⟩ := h
    obtain ⟨a,ha,hac⟩ := pivot_contact hj hv hC
    refine ⟨{a},singleton_subset_iff.mpr ha,by simp,?_⟩
    intro B hb
    exact save_one hC he ⟨a,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hac,
      fun h' => (mem_sdiff.mp h').2 (mem_inter.mp ha).2⟩,
      mem_union_right _ (singleton_subset_iff.mp hb)⟩⟩
  push_neg at h
  refine ⟨∅,empty_subset _,by simp,?_⟩
  intro B _
  refine le_trans (le_of_eq (sum_eq_zero ?_)) (Nat.zero_le _)
  intro C hC
  have := h C hC
  unfold allowance
  omega

#print axioms prescribe_link

/-- If only one terminal link remains, use it as a high link.
Its deletion pays for the repair even if the sample misses it. -/
private theorem force_last (hj : Joins g Q U) (h1 : (Q ∩ border g U).card = 1)
    (hs : ∀ T P : Finset E, Joins g T U → (T ∩ border g U).card ≠ 1 →
      ((T ∩ border g U).card = 0 → ((border g U \ T) ∩ P).Nonempty) →
      SearchStep g T (T \ contacts g U) U P ∅ (allowance g T P U)) :
    SearchStep g Q (Q \ contacts g U) U P ∅ (allowance g Q P U) := by
  obtain ⟨a,ha⟩ := card_eq_one.mp h1
  obtain ⟨haq,hab⟩ := mem_inter.mp (show a ∈ Q ∩ border g U by rw [ha]; simp)
  have hnone : Q.erase a ∩ border g U = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro e he
    obtain ⟨he,heb⟩ := mem_inter.mp he
    have h : e ∈ Q ∩ border g U := mem_inter.mpr ⟨(mem_erase.mp he).2,heb⟩
    rw [ha] at h
    exact (mem_erase.mp he).1 (mem_singleton.mp h)
  have hh : Flat g (Q.erase a) (fun i => decide (i ∈ U)) := by
    intro e he
    have hn : e ∉ border g U := fun hb =>
      not_mem_empty e (hnone ▸ (show e ∈ Q.erase a ∩ border g U from mem_inter.mpr ⟨he,hb⟩))
    simpa using (show (g e).1 ∈ U ↔ (g e).2 ∈ U by simpa using hn)
  have hf := SearchStep.force P haq hh (by simpa using hab)
  have hj' : Joins g (Q.erase a) U := by
    intro i hi j hj' f ht
    apply hj i hi j hj' f
    intro e he
    obtain ⟨he,hU⟩ := mem_inter.mp he
    refine ht e (mem_inter.mpr ⟨mem_erase.mpr ⟨?_,he⟩,hU⟩)
    rintro rfl
    exact mem_border.mp hab (iff_of_true (mem_inside.mp hU).1 (mem_inside.mp hU).2)
  have hn := hs _ (P ∪ {a}) hj' (by simp [hnone]) (fun _ =>
    ⟨a,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hab,not_mem_erase _ _⟩,by simp⟩⟩)
  have hout := hf.compose hn (erase_subset _ _) sdiff_subset (by simp)
  have he : Q.erase a \ contacts g U = Q \ contacts g U := by
    ext e
    by_cases h : e = a
    · simp [h,border_contacts g U hab]
    simp [h]
  rw [empty_union,he,zero_add] at hout
  exact hout.weaken Subset.rfl Subset.rfl Subset.rfl (by simp [allowance,hnone])

/-- The bound holds with any number of components after removal of the first vertex. -/
theorem terminal_component (hn : U.Nonempty)
    (hd : ∀ v ∈ U, (star g v).card = 4)
    (hc : ∀ W ⊆ U, W.Nonempty → 4 ≤ (border g W).card)
    (hj : Joins g Q U)
    (h0 : (Q ∩ border g U).card = 0 → ((border g U \ Q) ∩ P).Nonempty) :
    SearchStep g Q (Q \ contacts g U) U P ∅ (allowance g Q P U) := by
  induction U using Finset.strongInductionOn generalizing Q P with
  | _ U ih =>
    have core : ∀ Q P : Finset E, Joins g Q U → (Q ∩ border g U).card ≠ 1 →
        ((Q ∩ border g U).card = 0 → ((border g U \ Q) ∩ P).Nonempty) →
        SearchStep g Q (Q \ contacts g U) U P ∅ (allowance g Q P U) := by
      intro Q P hj h1 h0
      obtain ⟨v,hv,d,h4,h3,hpay⟩ := choose_pivot hd (hc U Subset.rfl hn)
        (quartic_border_even g U hd) h1 h0
      obtain ⟨J,hJ,hsmall,hsave⟩ := prescribe_link hj hv P
      obtain ⟨B,hB,hstep,hflat⟩ := search_pivot (P := P) (hd v hv) J hJ hsmall h4 h3
      let T := Q \ star g v
      let W := U.erase v
      let t := allowance g T (P ∪ B)
      have hrest : SearchStep g T (T \ contacts g W) W (P ∪ B) ∅
          (∑ C ∈ (clusters g T W).parts, t C) := by
        apply search_parts
        intro C hC D hD hcontacts
        obtain ⟨hne,hw,hjC,_⟩ := mem_clusters.mp hC
        have hsub : C ⊂ U := ⟨hw.trans (erase_subset _ _),fun h =>
          not_mem_erase v U (hw (h hv))⟩
        have hz : (D ∩ border g C).card = 0 → ((border g C \ D) ∩ (P ∪ B)).Nonempty := by
          intro hz
          rw [border_agree hD hcontacts] at hz
          exact (high_contact (P := P) hj hv hC hz hflat).mono
            (inter_subset_inter (sdiff_subset_sdiff Subset.rfl hD) Subset.rfl)
        have hci := ih C hsub hne (fun v h => hd v (hsub.1 h))
          (fun Y hY => hc Y (hY.trans hsub.1)) (joins_agree hjC hcontacts) hz
        exact hci.weaken Subset.rfl Subset.rfl Subset.rfl (allowance_mono hD hcontacts)
      have hdone := hstep.compose hrest sdiff_subset sdiff_subset (by simp [W])
      have hu : {v} ∪ W = U := by
        ext i
        by_cases h : i = v <;> simp [W,h,hv]
      have ht : T \ contacts g W = Q \ contacts g U := by
        unfold T W
        rw [sdiff_sdiff_left]
        exact congrArg (fun S => Q \ S) (contacts_pivot g U hv)
      rw [hu,ht] at hdone
      exact hdone.weaken Subset.rfl Subset.rfl Subset.rfl
        ((Nat.add_le_add_left (hsave B hB) d).trans hpay)
    by_cases h1 : (Q ∩ border g U).card = 1
    · exact force_last hj h1 core
    exact core Q P hj h1 h0

#print axioms terminal_component

/-- The search chooses the high links, the repair links, and pairs to mark.
Each interior vertex bears at most one mark. -/
theorem search_terminal_groups {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (I : Finset V) (hF : Iᶜ.Nonempty)
    (hc : ∀ f : V → Bool, Flat g univ f → ∀ i j, f i = f j)
    (hI : ∀ i ∈ I, (star g i).card = 4)
    (hcut : ∀ U ⊆ I, U.Nonempty → 4 ≤ (border g U).card) :
    ∃ A R : Finset E, ∃ L : Finset (V × Finset E),
      R ⊆ A ∧
      (∀ j ∈ L, j.1 ∈ I ∧ j.2 ⊆ star g j.1 ∧ j.2.card = 2 ∧ j.2 ⊆ A) ∧
      (∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i = j) ∧
      (∀ X : Finset E, (∀ v ∈ I, Even (X ∩ star g v).card) →
        ∃ D : Finset E, D.card ≤ (L.filter fun j => ¬ (X ∩ j.2).Nonempty).card ∧
        ∀ f : V → Bool, Flat g X f → Flat g R f → Flat g D f →
          ∀ i j, f i = f j) ∧
      A.card + 2 * R.card + 4 ≤ 2 * I.card + 4 * Iᶜ.card := by
  let M := (clusters g univ I).parts
  let t := allowance g univ ∅
  let T := univ \ contacts g I
  have hs : SearchStep g univ T I ∅ ∅ (∑ C ∈ M, t C) := by
    apply search_parts
    intro C hC D hD hs
    obtain ⟨hn,hsub,hj,_⟩ := mem_clusters.mp hC
    have h0 : (D ∩ border g C).card = 0 → ((border g C \ D) ∩ (∅ : Finset E)).Nonempty := by
      rw [border_agree hD hs,univ_inter]
      have := hcut C hsub hn
      omega
    have h := terminal_component hn (fun i hi => hI i (hsub hi))
      (fun U hu => hcut U (hu.trans hsub)) (joins_agree hj hs) h0
    exact h.weaken Subset.rfl Subset.rfl Subset.rfl (allowance_mono hD hs)
  have hend : SearchStep g T ∅ ∅ (∅ ∪ ∅) ∅ T.card := SearchStep.finish g T _
  obtain ⟨A,R,L,_,_,hR,hM,hL,hf,hw⟩ :=
    hs.compose hend (subset_univ _) (empty_subset _) (by simp)
  simp only [union_empty,empty_union] at hM
  refine ⟨A,R,L,hR,hM,hL,?_,?_⟩
  · intro X he
    obtain ⟨D,hD,hflat⟩ := hf X (fun i hi => he i (by simpa using hi))
    refine ⟨D,hD,?_⟩
    intro f hx hr hd i j
    exact hc f (hflat f hx hr hd (by simp [Flat])) i j
  have hs' : 2 * (∑ C ∈ M, t C) ≤ (border g I).card := by
    simpa only [univ_inter] using
      (sum_allowance g univ ∅ M).trans (sum_part_border g univ I)
  have ht : T.card + (contacts g I).card = Fintype.card E := by
    simpa [T] using card_sdiff_add_card_inter univ (contacts g I)
  have hv : I.card + Iᶜ.card = Fintype.card V := card_add_card_compl I
  have htop := quartic_contacts g I hI
  have hsmall := (clusters g ∅ univ).card_parts_le_card
  obtain ⟨v,_⟩ := hF
  have hpos : 0 < (clusters g univ univ).parts.card :=
    card_pos.mpr ⟨_,(clusters g univ univ).part_mem.mpr (mem_univ v)⟩
  simp only [searchValue,card_univ,card_empty] at hw hsmall
  omega

#print axioms search_terminal_groups

end
end RailBridge.Paired
