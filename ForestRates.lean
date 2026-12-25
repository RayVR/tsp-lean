import PinnedTrees

/-!
# Two sets of low frequencies on a forest

At each vertex, split the incident forest edges into two groups.
Each nonempty group has odd size. The forest permits a choice of
group names at each vertex that agrees at both ends of each edge.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {G : E → V × V}
    {T : Finset E}

omit [Fintype E] in
private theorem forest_signs (h : ∀ d ∈ T, ¬ Spans G (T.erase d) {d})
    (a : E → Bool) {R : Finset E} (hr : R ⊆ T) :
    ∃ z : V → Bool, ∀ d ∈ R, (z (G d).1 ^^ z (G d).2) = a d := by
  induction R using Finset.induction_on with
  | empty => exact ⟨fun _ => false,by simp⟩
  | @insert d R hd ih =>
    obtain ⟨z,hz⟩ := ih ((subset_insert d R).trans hr)
    by_cases he : (z (G d).1 ^^ z (G d).2) = a d
    · exact ⟨z,(forall_mem_insert _ _ _).mpr ⟨he,hz⟩⟩
    have h' := h d (hr (mem_insert_self d _))
    simp only [Spans,mem_singleton,forall_eq] at h'
    push_neg at h'
    obtain ⟨f,hf,hne⟩ := h'
    refine ⟨fun v => f v ^^ z v,(forall_mem_insert _ _ _).mpr ⟨?_,fun e ho => ?_⟩⟩
    · change ((f (G d).1 ^^ z (G d).1) ^^ (f (G d).2 ^^ z (G d).2)) = a d
      revert he hne
      cases f (G d).1 <;> cases f (G d).2 <;> cases z (G d).1 <;>
        cases z (G d).2 <;> cases a d <;> decide
    have hh : e ∈ T.erase d := mem_erase.mpr ⟨fun he => hd (he ▸ ho),hr (mem_insert_of_mem ho)⟩
    change ((f (G e).1 ^^ z (G e).1) ^^ (f (G e).2 ^^ z (G e).2)) = a e
    rw [hf e hh,← hz e ho]
    cases f (G e).2 <;> cases z (G e).1 <;> cases z (G e).2 <;> rfl

private theorem odd_halves (A : Finset E) :
    ∃ l : E → Bool, ∀ b, (color l b ∩ A).card = 0 ∨ Odd (color l b ∩ A).card := by
  by_cases h : A.card = 0 ∨ Odd A.card
  · refine ⟨fun _ => false,fun b => ?_⟩
    cases b <;> simp [color] at h ⊢
    exact h
  obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero (mt Or.inl h))
  refine ⟨fun d => decide (d = e),fun b => Or.inr ?_⟩
  cases b
  · rw [show color (fun d => decide (d = e)) false ∩ A = A.erase e by ext; simp [color],
      card_erase_of_mem he,Nat.odd_iff]
    simp only [Nat.odd_iff] at h
    omega
  rw [show color (fun d => decide (d = e)) true ∩ A = {e} by
        ext d
        by_cases hd : d = e <;> simp [color,hd,he],
    card_singleton]
  decide

variable [DecidableEq V]

theorem forest_halves (h : ∀ d ∈ T, ¬ Spans G (T.erase d) {d}) (R : Finset E) (hr : R ⊆ T) :
    ∃ l : E → Bool, ∀ b v, (color l b ∩ R ∩ star G v).card = 0 ∨
      Odd (color l b ∩ R ∩ star G v).card := by
  choose t ht using fun v => odd_halves (R ∩ star G v)
  obtain ⟨z,hz⟩ := forest_signs h (fun d => t (G d).1 d ^^ t (G d).2 d) hr
  let l (d : E) := z (G d).1 ^^ t (G d).1 d
  have he (d) (hd : d ∈ R) (v) (hv : d ∈ star G v) : l d = (z v ^^ t v d) := by
    have h' : (G d).1 = v ∨ (G d).2 = v := by
      simp only [star,mem_filter] at hv
      by_cases ha : (G d).1 = v
      · exact .inl ha
      simpa [ha] using hv
    rcases h' with rfl|rfl
    · rfl
    have hh := hz d hd
    unfold l
    revert hh
    cases z (G d).1 <;> cases z (G d).2 <;> cases t (G d).1 d <;>
      cases t (G d).2 d <;> decide
  refine ⟨l,fun b v => ?_⟩
  have eq : color l b ∩ R ∩ star G v = color (t v) (z v ^^ b) ∩ (R ∩ star G v) := by
    ext d
    by_cases hd : d ∈ R <;> by_cases hv : d ∈ star G v <;> simp [color,hd,hv]
    rw [he d hd v hv]
    cases z v <;> simp
  rw [eq]
  exact ht v _

omit [DecidableEq V] in
private theorem reserve_omission (hT : Connected G T)
    (hU : Connected G Tᶜ) (d : E) :
    ∃ R ⊆ T, Connected G (insert d R) ∧ Connected G (Rᶜ.erase d) := by
  by_cases hh : Connected G (Tᶜ.erase d)
  · exact ⟨T,Subset.rfl,connected_mono hT (subset_insert _ _),hh⟩
  have hc : Connected G (insert d ∅ ∪ Tᶜ.erase d) := by
    refine connected_mono hU fun a ha => ?_
    by_cases he : a = d
    · exact mem_union_left _ (mem_insert.mpr (.inl he))
    exact mem_union_right _ (mem_erase.mpr ⟨he,ha⟩)
  obtain ⟨e,he,_,h₁,h₂⟩ := transfer_edge (F := T) (Subset.refl ∅)
    (by simpa using hT) hc (by simpa using hh)
  have hd : e ≠ d := by
    intro h
    subst e
    exact hh (by simpa [show d ∈ T from he] using hU)
  refine ⟨T.erase e,erase_subset _ _,by simpa using h₁,connected_mono h₂ ?_⟩
  rw [empty_union]
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · exact mem_erase.mpr ⟨hd,by simp⟩
  exact mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_compl.mpr fun h =>
    mem_compl.mp (mem_erase.mp ha).2 (mem_erase.mp h).2⟩

/-- Exchange one edge if the complementary tree needs the omission.
The split then applies to the edges that remain in the first tree. -/
theorem pinned_halves {g : E → Option V × Option V} [Fintype V] (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V)) (o : V)
    {K : Finset E} (hk : K.card ≤ 2) (d : E) :
    ∃ T, Connected (interior g o) (insert d T) ∧ Connected (interior g o) (Tᶜ.erase d) ∧
      Disjoint T K ∧ Disjoint T (star g none) ∧
      ∀ R ⊆ T, ∃ l : E → Bool,
        ∀ b v, ((color l b ∩ R).erase d ∩ star g v).card = 0 ∨
          Odd ((color l b ∩ R).erase d ∩ star g v).card := by
  obtain ⟨A,hA,hB,hAk,hAe⟩ := pinned_tree hg h6 hn o hk
  obtain ⟨T,ht,hT,hU⟩ := reserve_omission hA hB d
  have hk' := hAk.mono_left ht
  have he (a) (ha : a ∈ T) : ¬ Spans (interior g o) (T.erase a) {a} :=
    fun H => hAe a (ht ha) fun z hz => H z fun e he => hz e
      (mem_erase.mpr ⟨(mem_erase.mp he).1,ht (mem_erase.mp he).2⟩)
  have hn' (a) (ha : a ∈ T) : (interior g o a).1 ≠ (interior g o a).2 := by
    intro eq
    apply he a ha
    intro z _ e hh
    rw [mem_singleton.mp hh,eq]
  have hu : Disjoint T (star g none) := by
    refine disjoint_left.mpr fun a ha => ?_
    have hh := hn' a ha
    rcases hm : g a with ⟨_|i,_|j⟩ <;> simp [star,interior,hm] at hh ⊢
  refine ⟨T,hT,hU,hk',hu,fun R hr => ?_⟩
  obtain ⟨l,hl⟩ := forest_halves he _ ((erase_subset d R).trans hr)
  refine ⟨l,fun b v => ?_⟩
  cases v with
  | none =>
    left
    exact card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp
      ((hu.mono_left hr).mono_left ((erase_subset _ _).trans inter_subset_right)))
  | some v =>
    have eq : (color l b ∩ R).erase d ∩ star g (some v) =
        color l b ∩ R.erase d ∩ star (interior g o) v := by
      ext a
      by_cases ha : a ∈ R
      · have hh := hn' a (hr ha)
        rcases hm : g a with ⟨_|i,_|j⟩ <;>
          simp [star,interior,hm,ha,and_comm,and_left_comm,and_assoc] at hh ⊢
      simp [ha]
    rw [eq]
    exact hl b v

#print axioms pinned_halves
end
end RailBridge.Paired
