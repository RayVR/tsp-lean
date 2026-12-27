import FactorContacts.Contacts

/-!
# Adjacent vertices with enough contacts have the same group

At threshold t, add every outside vertex with at least t contacts.
The resulting regions have no edges between them.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}

def near (g : E → V × V) (L : Finset V) (t : ℕ) : Finset V :=
  Lᶜ.filter fun v => t ≤ (portsTo g L v).card

def reach (g : E → V × V) (L : Finset V) (t : ℕ) := L ∪ near g L t

def region (g : E → V × V) (L : Finset V) (t : ℕ) (f : V → Finset V) (B : Finset V) :=
  (reach g L t).filter fun v => tag g L f v = B

theorem near_disjoint (g : E → V × V) (L : Finset V) (t : ℕ) : Disjoint L (near g L t) :=
  disjoint_left.mpr fun _ h h' => mem_compl.mp (mem_filter.mp h').1 h

theorem in_near : v ∈ near g L t ↔ v ∉ L ∧ t ≤ (portsTo g L v).card := by simp [near]

theorem outside_reach : v ∉ reach g L t ↔ v ∉ L ∧ (portsTo g L v).card < t := by
  by_cases h : v ∈ L <;> simp [reach,in_near,h]

theorem in_region : v ∈ region g L t f B ↔ v ∈ reach g L t ∧ tag g L f v = B := by
  simp only [region,mem_filter]

theorem region_subset (g : E → V × V) (L : Finset V) (t : ℕ) (f : V → Finset V) (B : Finset V) :
    region g L t f B ⊆ reach g L t := filter_subset _ _

theorem in_inner (hv : v ∈ L) : v ∈ region g L t f B ↔ f v = B := by
  rw [in_region,tag_in _ _ hv,reach,and_iff_right (mem_union_left _ hv)]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem tip_left (g : E → V × V) (e : E) : tip g (g e).1 e = (g e).2 := by simp [tip]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem tip_right (hl : ∀ e, (g e).1 ≠ (g e).2) (e : E) :
    tip g (g e).2 e = (g e).1 := by simp [tip,hl e]

private theorem tag_terminal (hs : Separated L (labels g D k) t f) (hp : Proper g k)
    (hu : u ∈ near g L t) (hv : v ∈ L) (he : e ∈ star g u) (htip : tip g u e = v) :
    tag g L f u = tag g L f v := by
  obtain ⟨hn,ht⟩ := in_near.mp hu
  have hb := (tip_in hn he).mpr (htip.symm ▸ hv)
  rw [tag_in g f hv,← hs.agree hp hn (.inl ht) (mem_inter.mpr ⟨hb,he⟩),htip]

private theorem overlap (hp : Proper g k) (hu : u ∈ near g L t) (hv : v ∈ near g L t)
    (he : e ∈ star g u) (he' : e ∈ star g v) (hn : e ∉ border g L) (ht : 2 ≤ t) :
    t ≤ 2 * (contact g L k u ∩ contact g L k v).card := by
  have ha : contact g L k u ∪ contact g L k v ⊆ univ.erase (k e) := by
    intro a ha
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (mem_union.mp ha).elim (not_contact hp he hn) (not_contact hp he' hn)
  have hh := card_le_card ha
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hh
  have h := card_union_add_card_inter (contact g L k u) (contact g L k v)
  rw [contact_size hp,contact_size hp] at h
  have := (in_near.mp hu).2
  have := (in_near.mp hv).2
  omega

theorem Separated.internal (hs : Separated L (labels g D k) t f) (hp : Proper g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (ht : 2 ≤ t) (ht' : t ≤ 6)
    (hu : (g e).1 ∈ reach g L t) (hv : (g e).2 ∈ reach g L t) :
    tag g L f (g e).1 = tag g L f (g e).2 := by
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · rw [tag_in _ _ hu,tag_in _ _ hv]; exact hs.direct ht' hu hv
  · exact (tag_terminal hs hp hv hu (star_right hl e) (tip_right hl e)).symm
  · exact tag_terminal hs hp hu hv (star_left hl e) (tip_left _ _)
  have hn : e ∉ border g L := fun h => mem_border.mp h
    (iff_of_false (in_near.mp hu).1 (in_near.mp hv).1)
  exact hs.across hp (in_near.mp hu).1 (in_near.mp hv).1 (star_left hl e) (tip_left _ _)
    (.inl (in_near.mp hu).2) (.inl (in_near.mp hv).2) (by omega)
    (overlap hp hu hv (star_left hl e) (star_right hl e) hn ht)

theorem Separated.region_size (hs : Separated (large g D) (labels g D k) t f) (ht : t ≤ 6)
    (hb : B ∈ (large g D).image f) : 4 ≤ (region g (large g D) t f B).card := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  let H := (large g D).filter fun u => f u = f v
  have hc : Closed g D H := by
    intro e he
    have hv' := large_closed g D e he
    simp only [H,mem_filter,hv']
    by_cases h : (g e).2 ∈ large g D
    · rw [hs.direct ht (hv'.mpr h) h]
    simp [h]
  have hh : H ⊆ region g (large g D) t f (f v) :=
    fun _ h => (in_inner (mem_filter.mp h).1).mpr (mem_filter.mp h).2
  exact (large_size hc (filter_subset _ _) ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩).trans (card_le_card hh)

end
end RailBridge.FactorSwap
