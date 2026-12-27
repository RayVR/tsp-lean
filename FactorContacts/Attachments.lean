import FactorContacts.Missed

/-!
# A further extension at threshold two

At a vertex with one contact, consider the rows whose component
misses all large parts. If there are two such rows, each remaining
edge belongs to one or both of them.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}
    {w : V}

def oneContact (g : E → V × V) (L : Finset V) :=
  Lᶜ.filter fun v => (portsTo g L v).card = 1

def noContact (g : E → V × V) (L : Finset V) :=
  Lᶜ.filter fun v => (portsTo g L v).card = 0

def attached (g : E → V × V) (D : Finset E) (k : E → Fin 4) (L : Finset V) :=
  (oneContact g L).filter fun v => 2 ≤ (missed g D k L v).card

def extraRegion (g : E → V × V) (D : Finset E) (k : E → Fin 4)
    (L : Finset V) (f : V → Finset V) (B : Finset V) :=
  (attached g D k L).filter fun v => tag g L f v = B

theorem in_single : v ∈ oneContact g L ↔ v ∉ L ∧ (portsTo g L v).card = 1 := by simp [oneContact]

theorem in_none : v ∈ noContact g L ↔ v ∉ L ∧ (portsTo g L v).card = 0 := by simp [noContact]

theorem in_attached : v ∈ attached g D k L ↔
    v ∉ L ∧ (portsTo g L v).card = 1 ∧ 2 ≤ (missed g D k L v).card := by
  simp [attached,in_single,and_assoc]

theorem no_single (g : E → V × V) (L : Finset V) :
    Disjoint (noContact g L) (oneContact g L) := by
  refine disjoint_left.mpr fun v h h' => ?_
  have := (in_none.mp h).2
  have := (in_single.mp h').2
  omega

theorem extra_disjoint (g : E → V × V) (D : Finset E)
    (k : E → Fin 4) (L : Finset V) (f : V → Finset V) (B : Finset V) :
    Disjoint (reach g L 2) (extraRegion g D k L f B) := by
  refine disjoint_left.mpr fun v h h' => ?_
  obtain ⟨hv,hp,_⟩ := in_attached.mp (mem_filter.mp h').1
  exact (outside_reach.mpr ⟨hv,by omega⟩) h

private theorem attached_uses (hp : Proper g k) (hv : v ∈ attached g D k L)
    (he : e ∈ star g v) (hn : e ∉ border g L) :
    (occurrences (missed g D k L v) (k e)).Nonempty := by
  obtain ⟨hv,hc,hz⟩ := in_attached.mp hv
  have hk := not_contact hp he hn
  by_contra h
  have hs : missed g D k L v ⊆ univ.filter (fun i : Duo =>
      Disjoint i.val (insert (k e) (contact g L k v))) := by
    intro i hi
    have ha : k e ∉ i.val := fun h' => h ⟨i,mem_filter.mpr ⟨hi,h'⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,by simp [ha,missed_avoids hv hi]⟩
  have hh := card_le_card hs
  rw [omit_colors,card_insert_of_not_mem hk,contact_size hp,hc] at hh
  exact (by decide : ¬2 ≤ (4 - (1+1)).choose 2) (hz.trans hh)

theorem Separated.attached_link (hs : Separated L (labels g D k) 2 f) (hp : Proper g k)
    (hv : v ∈ attached g D k L) (he : e ∈ portsTo g (reach g L 2) v) :
    tag g L f (tip g v e) = tag g L f v := by
  obtain ⟨hn,hc,_⟩ := in_attached.mp hv
  have ho : v ∉ reach g L 2 := outside_reach.mpr ⟨hn,by omega⟩
  have he' := (mem_inter.mp he).2
  rcases mem_union.mp (tip_large ho he) with h|h
  · rw [tag_in g f h]
    exact hs.agree hp hn (.inr hc.le) (mem_inter.mpr ⟨(tip_in hn he').mpr h,he'⟩)
  have hw := (in_near.mp h).1
  have hb : e ∉ border g L := fun hb => hw ((tip_in hn he').mp hb)
  obtain ⟨i,hi⟩ := attached_uses hp hv he' hb
  have hh := edge_overlap hp hn hc he' h hi
  exact (hs.across hp hn hw he' rfl (.inr hc.le) (.inl (in_near.mp h).2)
    (by decide) (by omega)).symm

private theorem double_color (hp : Proper g k) (hv : v ∈ oneContact g L)
    (hw : w ∈ oneContact g L) (he : e ∈ star g v) (ht : tip g v e = w)
    (ho : 2 ≤ (occurrences (missed g D k L v) (k e)).card) :
    0 < (contact g L k v ∩ contact g L k w).card := by
  subst w
  obtain ⟨hn,hp1⟩ := in_single.mp hv
  obtain ⟨hn',hp2⟩ := in_single.mp hw
  by_contra! hz
  have hs : occurrences (missed g D k L v) (k e) ⊆ univ.filter (fun i : Duo =>
      Disjoint i.val (contact g L k v ∪ contact g L k (tip g v e))) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,disjoint_union_right.mpr
      ⟨missed_avoids hn (mem_filter.mp hi).1,missed_avoids hn' (missed_tip he hi)⟩⟩
  have hh := card_le_card hs
  have hu := card_union_add_card_inter (contact g L k v) (contact g L k (tip g v e))
  rw [contact_size hp,contact_size hp] at hu
  rw [omit_colors,show (contact g L k v ∪ contact g L k (tip g v e)).card = 2 by omega] at hh
  exact (by decide : ¬2 ≤ (4 - 2).choose 2) (ho.trans hh)

theorem Separated.double_link (hs : Separated L (labels g D k) 2 f) (hg : Quartic g)
    (hp : Proper g k) (hv : v ∈ extraRegion g D k L f B) (he : e ∈ star g v)
    (hn : e ∉ portsTo g L v) (ho : 2 ≤ (occurrences (missed g D k L v) (k e)).card) :
    tip g v e ∈ noContact g L ∨ tip g v e ∈ extraRegion g D k L f B := by
  obtain ⟨hv,hb⟩ := mem_filter.mp hv
  obtain ⟨hu,hc,_⟩ := in_attached.mp hv
  have hn' : tip g v e ∉ L := fun h => hn (mem_inter.mpr ⟨(tip_in hu he).mpr h,he⟩)
  have hz : 2 ≤ (missed g D k L (tip g v e)).card := ho.trans
    (card_le_card fun _ hi => missed_tip he hi)
  by_cases h : (portsTo g L (tip g v e)).card = 0
  · exact .inl (in_none.mpr ⟨hn',h⟩)
  have hw : (portsTo g L (tip g v e)).card = 1 := by
    by_contra h1
    have h2 := missed_near (D := D) hg hp (in_near.mpr ⟨hn',show
      2 ≤ (portsTo g L (tip g v e)).card by omega⟩)
    omega
  have hh := double_color hp (in_single.mpr ⟨hu,hc⟩) (in_single.mpr ⟨hn',hw⟩) he rfl ho
  refine .inr (mem_filter.mpr ⟨in_attached.mpr ⟨hn',hw,hz⟩,?_⟩)
  exact (hs.across hp hu hn' he rfl (.inr hc.le) (.inr hw.le)
    (by decide) (by omega)).symm.trans hb

#print axioms Separated.double_link

end
end RailBridge.FactorSwap
