import CycleMidpoint.Contacts
import CycleMidpoint.Stable
import IncidenceFlow

/-!
# The intersection graph of the chosen cycles
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}

def meet (g : E → V × V) (P : Finset (Finset E)) (A B : ↥P) : Prop :=
  A ≠ B ∧ (vertices g A.val ∩ vertices g B.val).Nonempty

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem meet_symm (g : E → V × V) (P : Finset (Finset E)) : Symmetric (meet g P) := by
  rintro A B ⟨hne,h⟩
  exact ⟨hne.symm, by rw [inter_comm]; exact h⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem meet_irrefl (g : E → V × V) (P : Finset (Finset E)) : Irreflexive (meet g P) :=
  fun _ h => h.1 rfl

theorem Maximum.meet_connected (h : Maximum g P) (hq : Quartic g) :
    ConnectedAway (meet g P) ∅ := by
  classical
  intro f hf A _ B _
  let p : V → Bool := fun v => decide (∃ C : ↥P, v ∈ vertices g C.val ∧ f C = true)
  have hp {C : ↥P} {v} (hv : v ∈ vertices g C.val) : p v = f C := by
    apply Bool.eq_iff_iff.mpr
    simp only [p, decide_eq_true_eq]
    constructor
    · rintro ⟨D, hd, hd'⟩
      rcases eq_or_ne C D with rfl|hne
      · exact hd'
      · exact (hf C (not_mem_empty _) D (not_mem_empty _)
          ⟨hne, v, mem_inter.mpr ⟨hv, hd⟩⟩).trans hd'
    · exact fun hc => ⟨C, hv, hc⟩
  have hp' (e : E) (_ : e ∈ (univ : Finset E)) : p (g e).1 = p (g e).2 := by
    have hcov : e ∈ P.biUnion id := by rw [h.cover (quartic_even hq)]; exact mem_univ _
    obtain ⟨C, hc, he⟩ := mem_biUnion.mp hcov
    have hv := ends_mem (g := g) (A := C) he
    exact (hp (C := ⟨C,hc⟩) hv.1).trans (hp (C := ⟨C,hc⟩) hv.2).symm
  obtain ⟨e, he⟩ := h.ne A.prop
  obtain ⟨d, hd⟩ := h.ne B.prop
  exact (hp (C := A) (ends_mem he).1).symm.trans
    ((connected_of_four_cuts hq.cuts p hp' _ _).trans (hp (C := B) (ends_mem hd).1))

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem two_vertices (hl : ∀ e, (g e).1 ≠ (g e).2) (hn : A.Nonempty) :
    2 ≤ (vertices g A).card := by
  obtain ⟨e, he⟩ := hn
  have hv := ends_mem (g := g) he
  exact one_lt_card.mpr ⟨_, hv.1, _, hv.2, hl e⟩

theorem Circuit.three (h : Circuit g A) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v w : V, v ≠ w → (star g v ∩ star g w).card ≤ 1) :
    3 ≤ (vertices g A).card := by
  by_contra! hsmall
  have ha := two_vertices hl h.ne
  obtain ⟨v,hv,w,hw,hvw⟩ := one_lt_card.mp ha
  have hc := h.card hl
  have h₁ : A ⊆ star g v := by
    have he : A ∩ star g v = A :=
      eq_of_subset_of_card_le inter_subset_left (by rw [h.degree hl hv]; omega)
    exact inter_eq_left.mp he
  have h₂ : A ⊆ star g w := inter_eq_left.mp (eq_of_subset_of_card_le
    inter_subset_left (by rw [h.degree hl hw]; omega))
  have := (card_le_card (subset_inter h₁ h₂)).trans (hs _ _ hvw)
  omega

theorem Maximum.through (h : Maximum g P) (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : V) : ∃ A B : ↥P, meet g P A B ∧ v ∈ vertices g A.val ∧ v ∈ vertices g B.val := by
  have hstar : (star g v).Nonempty := card_pos.mp (by rw [hq.degree]; decide)
  obtain ⟨e, he⟩ := hstar
  have hcov : e ∈ P.biUnion id := by rw [h.cover (quartic_even hq)]; exact mem_univ _
  obtain ⟨A, ha, heA⟩ := mem_biUnion.mp hcov
  have hv : v ∈ vertices g A := (vertex_iff hl).mpr ⟨e, mem_inter.mpr ⟨heA, he⟩⟩
  obtain ⟨B, hb, hne, hv'⟩ := h.partner hq hl ha hv
  refine ⟨⟨A,ha⟩, ⟨B,hb⟩, ⟨?_, v, mem_inter.mpr ⟨hv,hv'⟩⟩, hv, hv'⟩
  exact fun heq => hne (congrArg Subtype.val heq)

theorem Maximum.other (h : Maximum g P) (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v w : V, v ≠ w → (star g v ∩ star g w).card ≤ 1)
    {a b : ↥P} (hab : meet g P a b) : ∃ d : ↥P, d ∉ ({a,b} : Finset ↥P) := by
  have hca := (h.circuit a.prop).three hl hs
  have hcb := h.contacts_le_two hl a.prop b.prop (fun h => hab.1 (Subtype.ext h))
  have hn : ¬ vertices g a.val ⊆ vertices g b.val := fun hsub => by
    rw [inter_eq_left.mpr hsub] at hcb
    omega
  obtain ⟨u, hua, hub⟩ := not_subset.mp hn
  obtain ⟨D, hd, had, hud⟩ := h.partner hq hl a.prop hua
  refine ⟨⟨D, hd⟩, ?_⟩
  simp only [mem_insert, mem_singleton]
  rintro (h'|h')
  · exact had (congrArg Subtype.val h'.symm)
  · exact hub ((congrArg Subtype.val h' : D = b.val) ▸ hud)

theorem Best.three_neighbors {r : V} (h : Best g r P) (hq : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hn : LongCycles g r)
    (a : ↥P) (hr : r ∉ vertices g a.val) :
    ∃ b c d : ↥P, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ meet g P a b ∧ meet g P a c ∧ meet g P a d := by
  have ha := h.circuit a.prop
  let n := if a.val.card = 3 then 1 else 2
  have hbig : 2 * n < (vertices g a.val).card := by
    have h₂ := two_vertices hl ha.ne
    have hc := ha.card hl
    have he := hn ha hr
    unfold n
    split <;> omega
  have hsize (b : ↥P) (hb : meet g P a b) : (vertices g a.val ∩ vertices g b.val).card ≤ n := by
    have hab : a.val ≠ b.val := fun he => hb.1 (Subtype.ext he)
    unfold n
    split
    · exact h.triangle_contacts hn a.prop b.prop hab (by assumption) hr
    · exact h.contacts_le_two hl a.prop b.prop hab
  have hnext (v : V) (hv : v ∈ vertices g a.val) :
      ∃ b : ↥P, meet g P a b ∧ v ∈ vertices g b.val := by
    obtain ⟨B, hb, hab, hvb⟩ := h.partner hq hl a.prop hv
    exact ⟨⟨B,hb⟩, ⟨fun e => hab (congrArg Subtype.val e), v,
      mem_inter.mpr ⟨hv,hvb⟩⟩, hvb⟩

  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (vertices g a.val).card by omega)
  obtain ⟨b, hb, _⟩ := hnext v hv
  have hbc := hsize b hb
  have hsub : ¬ vertices g a.val ⊆ vertices g b.val := by
    intro hsub
    rw [inter_eq_left.mpr hsub] at hbc
    omega
  obtain ⟨w, hw, hwb⟩ := not_subset.mp hsub
  obtain ⟨c, hc, hwc⟩ := hnext w hw
  have hne : b ≠ c := by rintro rfl; contradiction
  have hsub' : ¬ vertices g a.val ⊆ vertices g b.val ∪ vertices g c.val := by
    intro hsub'
    have hc' := hsize c hc
    have hu := card_union_le (vertices g a.val ∩ vertices g b.val)
      (vertices g a.val ∩ vertices g c.val)
    rw [← inter_union_distrib_left, inter_eq_left.mpr hsub'] at hu
    omega
  obtain ⟨u, hu, hu'⟩ := not_subset.mp hsub'
  obtain ⟨d, hd, hud⟩ := hnext u hu
  exact ⟨b, c, d, hne, by rintro rfl; exact hu' (mem_union_left _ hud),
    by rintro rfl; exact hu' (mem_union_right _ hud), hb, hc, hd⟩

#print axioms Best.three_neighbors

end CycleMidpoint
