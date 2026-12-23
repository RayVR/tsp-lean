import UniformRank.Moments
import EvenPairing

/-! A six-edge cut that contains a specified pair can induce only one split at a second vertex. -/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

variable {r v : V} {A B : Finset V}

private def towards (g : E → V × V) (r : V) (A : Finset V) :=
  (star g r).filter fun e => tip g r e ∈ A

omit [Fintype V] in
private theorem towards_away (hr : r ∉ A) :
    towards g r A = star g r ∩ border g A := by
  ext d
  simp only [towards,mem_filter,mem_inter]
  refine and_congr_right fun hd => ?_
  have he : d ∈ border g {r} := by simpa [border,star] using hd
  rcases (tip_edge he).2 with h | h <;> simp [mem_border,h,hr]

omit [Fintype V] [DecidableEq E] in
private theorem towards_insert (A : Finset V) (r : V) :
    towards g r (insert r A) = towards g r A := by
  ext e
  simp only [towards,mem_filter,mem_insert]
  refine and_congr_right fun he => ?_
  have hd : e ∈ border g {r} := by simpa [border,star] using he
  simp [(tip_edge hd).1]

omit [Fintype V] in
private theorem moved_border (hr : r ∉ A) :
    (border g (insert r A)).card + 2 * (towards g r A).card =
      (border g A).card + (star g r).card := by
  have h : border g (insert r A) =
      (border g A \ star g r) ∪ (star g r \ border g A) := by
    ext e
    by_cases h₁ : (g e).1 = r <;> by_cases h₂ : (g e).2 = r <;>
      simp [mem_border,star,h₁,h₂,hr]
  have hd : Disjoint (border g A \ star g r) (star g r \ border g A) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  rw [h,card_union_of_disjoint hd,towards_away hr]
  have ht := card_sdiff_add_card_inter (border g A) (star g r)
  rw [inter_comm] at ht
  have := card_sdiff_add_card_inter (star g r) (border g A)
  omega

private theorem two_in (hn : 4 ≤ Fintype.card V) (hg : Quartic g) (hs : SixCuts g)
    (hr : r ∉ A) (hc : 2 ≤ (towards g r A).card) : 2 ≤ A.card := by
  rw [towards_away hr] at hc
  by_contra! h
  by_cases ha : A.card = 0
  · rw [card_eq_zero.mp ha] at hc
    have : border g ∅ = ∅ := by ext; simp [mem_border]
    simp [this] at hc
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  have he : border g {v} = star g v := by ext; simp [border,star]
  rw [he] at hc
  have := hs.simple hg hn r v (by simpa using hr)
  omega

private theorem towards_compl (g : E → V × V) (r : V) (A : Finset V) :
    towards g r Aᶜ = star g r \ towards g r A := by
  ext e
  simp [towards]
  tauto

private theorem two_out (hn : 4 ≤ Fintype.card V) (hg : Quartic g) (hs : SixCuts g)
    (hr : r ∉ A) (hc : (towards g r A).card ≤ 2) (v : V) :
    2 ≤ (insert v A)ᶜ.card := by
  have ht : towards g r (insert r A)ᶜ = star g r \ towards g r A := by
    rw [towards_compl,towards_insert]
  have hl : 2 ≤ (towards g r (insert r A)ᶜ).card := by
    rw [ht,card_sdiff (show towards g r A ⊆ star g r from filter_subset _ _),hg.degree]
    omega
  have hh := two_in hn hg hs (r := r) (by simp) hl
  rw [card_compl,card_insert_of_not_mem hr] at hh
  rw [card_compl]
  have := card_insert_le v A
  omega

private theorem at_most_two (hn : 4 ≤ Fintype.card V) (hg : Quartic g) (hs : SixCuts g)
    (hr : r ∉ A) (hv : v ∉ A) (hc : (towards g r A).card ≤ 2)
    (hA : 2 ≤ A.card) (hcA : (border g A).card ≤ 6) :
    (towards g v A).card ≤ 2 := by
  have hl := hs (insert v A) ((card_le_card (subset_insert v A)).trans' hA)
    (two_out hn hg hs hr hc v)
  rw [← card_border_eq_boundary] at hl
  have hu := moved_border (g := g) hv
  rw [hg.degree] at hu
  omega

omit [Fintype V] in
private theorem towards_union (g : E → V × V) (v : V) (A B : Finset V) :
    towards g v (A ∪ B) = towards g v A ∪ towards g v B := by
  ext e
  simp [towards,and_or_left]

omit [Fintype V] in
private theorem towards_inter (g : E → V × V) (v : V) (A B : Finset V) :
    towards g v (A ∩ B) = towards g v A ∩ towards g v B := by
  ext e
  simp [towards]
  tauto

private theorem same_contacts (hn : 4 ≤ Fintype.card V) (hg : Quartic g) (hs : SixCuts g)
    (hr : r ∉ A) (hr' : r ∉ B) (hv : v ∉ A) (hv' : v ∉ B)
    (ht : towards g v A = towards g v B) (hvA : (towards g v A).card = 2)
    (ha : (border g A).card ≤ 6) (hb : (border g B).card ≤ 6)
    (h2 : (towards g r A).card = 2) (h2' : (towards g r B).card = 2) :
    towards g r A = towards g r B := by
  have hh : 2 ≤ (A ∩ B).card := by
    apply two_in hn hg hs (r := v) (by simp [hv])
    rw [towards_inter,← ht,inter_self,hvA]
  have hu : 2 ≤ (A ∩ B)ᶜ.card := by
    rw [card_compl]
    have hp := two_out hn hg hs hv hvA.le v
    rw [card_compl] at hp
    have := card_le_card (show A ∩ B ⊆ insert v A from inter_subset_left.trans (subset_insert v A))
    omega
  have hl := hs (A ∩ B) hh hu
  rw [← card_border_eq_boundary] at hl
  have hu' : (border g (A ∪ B)).card ≤ 6 := by
    have := border_submod g A B
    omega
  have hle := at_most_two (r := v) (v := r) (A := A ∪ B) hn hg hs (by simp [hv,hv'])
    (by simp [hr,hr']) (by rw [towards_union,← ht,union_idempotent,hvA])
    (hh.trans (card_le_card (inter_subset_left.trans subset_union_left))) hu'
  rw [towards_union] at hle
  exact (eq_of_subset_of_card_le subset_union_left (hle.trans h2.ge)).trans
    (eq_of_subset_of_card_le subset_union_right (hle.trans h2'.ge)).symm

private theorem orient_shore (hg : Quartic g) {a b : E} (ha : a ∉ star g r) (hb : b ∉ star g r)
    (hr : r ∉ A) (he : a ∈ border g A) (hf : b ∈ border g A)
    (hA : (border g A).card ≤ 6) (h2 : (star g r ∩ border g A).card = 2) (v : V) :
    ∃ B, r ∉ B ∧ v ∉ B ∧ a ∈ border g B ∧ b ∈ border g B ∧
      (border g B).card ≤ 6 ∧ (towards g r B).card = 2 ∧
      (towards g r B = star g r ∩ border g A ∨
       towards g r B = star g r \ (star g r ∩ border g A)) := by
  by_cases hv : v ∈ A
  · have hc : towards g r (insert r A)ᶜ = star g r \ (star g r ∩ border g A) := by
      rw [towards_compl,towards_insert,towards_away hr]
    have hh (e) (hd : e ∉ star g r) (he : e ∈ border g A) :
        e ∈ border g (insert r A)ᶜ := by
      by_cases h₁ : (g e).1 = r <;> by_cases h₂ : (g e).2 = r <;>
        simp [star,mem_border,h₁,h₂] at hd he ⊢
      tauto
    refine ⟨(insert r A)ᶜ,by simp,by simp [hv],hh a ha he,hh b hb hf,?_,?_,.inr hc⟩
    · have h := moved_border (g := g) hr
      rw [towards_away hr,h2,hg.degree] at h
      have hc' : border g (insert r A)ᶜ = border g (insert r A) := by
        ext d
        simp only [mem_border,mem_compl,not_iff_not]
      rw [hc']
      omega
    · rw [hc,card_sdiff inter_subset_left,hg.degree,h2]
  · exact ⟨A,hr,hv,he,hf,hA,by rw [towards_away hr,h2],.inl (towards_away hr)⟩

private theorem oriented_pair (hn : 4 ≤ Fintype.card V) (hg : Quartic g) (hs : SixCuts g)
    {a b : E} (ha : a ∈ star g v) (hb : b ∈ star g v) (hab : a ≠ b)
    (hr : r ∉ A) (hv : v ∉ A) (he : a ∈ border g A) (hf : b ∈ border g A)
    (hA : (border g A).card ≤ 6) (h2 : (towards g r A).card = 2) :
    towards g v A = {a,b} := by
  have h := at_most_two hn hg hs hr hv h2.le (two_in hn hg hs hr h2.ge) hA
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [card_pair hab]; exact h)
  rw [towards_away hv]
  exact insert_subset (mem_inter.mpr ⟨ha,he⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb,hf⟩))

/-- If two cuts induce a pair at the root and share a fixed interior pair at a vertex,
then the root pairs are equal or disjoint. -/
theorem same_root_split (hn : 4 ≤ Fintype.card V) (hg : Quartic g) (hs : SixCuts g)
    {a b c d e : E} (ha : a ∈ star g v) (hb : b ∈ star g v) (hab : a ≠ b)
    (har : a ∉ star g r) (hbr : b ∉ star g r) (hcd : c ≠ d) (hce : c ≠ e)
    (hr : r ∉ A) (hA : (border g A).card ≤ 6) (hac : a ∈ border g A) (hbc : b ∈ border g A)
    (ht : star g r ∩ border g A = {c,d})
    (hr' : r ∉ B) (hB : (border g B).card ≤ 6) (hac' : a ∈ border g B) (hbc' : b ∈ border g B)
    (ht' : star g r ∩ border g B = {c,e}) : d = e := by
  obtain ⟨S,hrs,hvs,has,hbs,hS,h2s,hst⟩ := orient_shore hg har hbr hr hac hbc hA
    (by rw [ht,card_pair hcd]) v
  obtain ⟨T,hrt,hvt,hat,hbt,hT,h2t,htt⟩ := orient_shore hg har hbr hr' hac' hbc' hB
    (by rw [ht',card_pair hce]) v
  have h₁ := oriented_pair hn hg hs ha hb hab hrs hvs has hbs hS h2s
  have h₂ := oriented_pair hn hg hs ha hb hab hrt hvt hat hbt hT h2t
  have hj := same_contacts hn hg hs hrs hrt hvs hvt (h₁.trans h₂.symm)
    (by rw [h₁,card_pair hab]) hS hT h2s h2t
  rw [ht] at hst
  rw [ht'] at htt
  have hm : c ∈ star g r :=
    (mem_inter.mp (show c ∈ star g r ∩ border g A by rw [ht]; simp)).1
  have hd : d ∈ star g r :=
    (mem_inter.mp (show d ∈ star g r ∩ border g A by rw [ht]; simp)).1
  have hu (f : E) : f ∈ towards g r S ↔ f ∈ towards g r T := by rw [hj]
  have hc := hu c
  have hk := hu d
  by_contra hne
  rcases hst with h|h <;> rcases htt with h'|h' <;>
    simp [h,h',hm,hd,hne,hcd.symm] at hc hk

#print axioms same_root_split

/-- A split at the root needs two or more vertices on each side. -/
theorem six_of_two_contacts (hn : 4 ≤ Fintype.card V) (hg : Quartic g) (hs : SixCuts g)
    (hr : r ∉ A) (hc : (star g r ∩ border g A).card = 2) : 6 ≤ (border g A).card := by
  rw [← towards_away hr] at hc
  rw [card_border_eq_boundary]
  refine hs _ (two_in hn hg hs hr hc.ge) ?_
  have := two_out hn hg hs hr hc.le r
  rw [card_compl,card_insert_of_not_mem hr] at this
  rw [card_compl]
  omega

#print axioms six_of_two_contacts

end
end RailBridge.Paired
