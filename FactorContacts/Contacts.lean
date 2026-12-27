import FactorContacts.Stars
import FactorSwaps.Adjoin

/-!
# Labels on the union of a factor and the free edges

A direct edge joins two vertices in three rows.
Two vertices with a common contact color also agree in one row
for each such color, if an edge joins them.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {i : Duo}

def labels (g : E → V × V) (D : Finset E) (k : E → Fin 4) (i : Duo) (v : V) :=
  cell g (factor k i ∪ D) v

theorem cell_same (hx : u ∈ cell g X v) : cell g X u = cell g X v :=
  (clusters g X univ).part_eq_of_mem (cell_mem _ _ _) hx

theorem cell_link (he : e ∈ X) : cell g X (g e).1 = cell g X (g e).2 :=
  cell_same ((cell_closed _ _ _ e he).mpr (mem_cell _ _ _))

theorem label_link (he : k e ∈ i.val) :
    labels g D k i (g e).1 = labels g D k i (g e).2 :=
  cell_link (mem_union_left _ (mem_factor.mpr he))

theorem label_tip (he : e ∈ star g v) (hi : k e ∈ i.val) :
    labels g D k i (tip g v e) = labels g D k i v :=
  cell_same (((cell_closed g (factor k i ∪ D) v).tip_iff he
    (mem_union_left _ (mem_factor.mpr hi))).mp (mem_cell _ _ _))

theorem Separated.direct (hs : Separated L (labels g D k) t f) (ht : t ≤ 6)
    (hu : (g e).1 ∈ L) (hv : (g e).2 ∈ L) : f (g e).1 = f (g e).2 := by
  apply hs.pair (I := univ.filter fun j : Duo => k e ∈ j.val)
  · rw [use_one]; exact ht
  · rw [← card_pos,use_one]; decide
  exact fun j hj => ⟨_,hu,_,hv,rfl,rfl,label_link (mem_filter.mp hj).2⟩

def contact (g : E → V × V) (L : Finset V) (k : E → Fin 4) (v : V) :=
  (portsTo g L v).image k

omit [Fintype V] in
theorem contact_size (hp : Proper g k) (L : Finset V) (v : V) :
    (contact g L k v).card = (portsTo g L v).card :=
  card_image_iff.mpr (ports_inj hp L v)

omit [Fintype V] in
theorem tip_large (hv : v ∉ L) (ha : e ∈ portsTo g L v) : tip g v e ∈ L :=
  (tip_in hv (mem_inter.mp ha).2).mp (mem_inter.mp ha).1

omit [Fintype V] in
theorem not_contact (hp : Proper g k) (he : e ∈ star g v) (hn : e ∉ border g L) :
    k e ∉ contact g L k v := by
  intro h
  obtain ⟨a,ha,hh⟩ := mem_image.mp h
  obtain rfl := colors_inj hp v (mem_inter.mp ha).2 he hh
  exact hn (mem_inter.mp ha).1

/-- The group of the first available contact. -/
def tag (g : E → V × V) (L : Finset V) (f : V → Finset V) (v : V) : Finset V :=
  if v ∈ L then f v else
    if h : (portsTo g L v).Nonempty then f (tip g v h.choose) else f v

omit [Fintype V] in
theorem tag_in (g : E → V × V) (f : V → Finset V) (hv : v ∈ L) :
    tag g L f v = f v := if_pos hv

theorem Separated.agree (hs : Separated L (labels g D k) t f) (hp : Proper g k)
    (hv : v ∉ L) (ht : t ≤ (portsTo g L v).card ∨ (portsTo g L v).card ≤ 1)
    (he : e ∈ portsTo g L v) : f (tip g v e) = tag g L f v := by
  have hn : (portsTo g L v).Nonempty := ⟨e,he⟩
  rw [tag,if_neg hv,dif_pos hn]
  rcases ht with ht|ht
  · exact hs.arms (w := tip g v) ht (ports_inj hp L v) (fun _ => tip_large hv)
      (fun _ _ ha _ hb ha' hb' => (label_tip (mem_inter.mp ha).2 ha').trans
        (label_tip (mem_inter.mp hb).2 hb').symm) he hn.choose_spec
  exact congrArg (f ∘ tip g v) (card_le_one_iff.mp ht he hn.choose_spec)

private def withColor (a b : Fin 4) : Duo :=
  if h : a ≠ b then duo a b h else duo 0 1 (by decide)

private theorem withColor_mem {a b : Fin 4} (h : a ≠ b) :
    a ∈ (withColor a b).val ∧ b ∈ (withColor a b).val := by simp [withColor,h,duo]

private theorem neighbor_row (hs : Separated L (labels g D k) t f) (hp : Proper g k)
    (hv : v ∉ L) (ht : t ≤ (portsTo g L v).card ∨ (portsTo g L v).card ≤ 1)
    {b : Fin 4} (hb : b ∈ contact g L k v) (hi : b ∈ i.val) :
    ∃ x ∈ L, f x = tag g L f v ∧ labels g D k i x = labels g D k i v := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hb
  exact ⟨_,tip_large hv he,hs.agree hp hv ht he,label_tip (mem_inter.mp he).2 hi⟩

theorem Separated.across (hs : Separated L (labels g D k) t f) (hp : Proper g k)
    (hu : u ∉ L) (hv : v ∉ L) (he : e ∈ star g u) (htip : tip g u e = v)
    (htu : t ≤ (portsTo g L u).card ∨ (portsTo g L u).card ≤ 1)
    (htv : t ≤ (portsTo g L v).card ∨ (portsTo g L v).card ≤ 1)
    (ht : 0 < t) (hc : t ≤ 2 * (contact g L k u ∩ contact g L k v).card) :
    tag g L f u = tag g L f v := by
  let C := contact g L k u ∩ contact g L k v
  have hn : k e ∉ contact g L k u := not_contact hp he
    (fun h => hv (htip ▸ (tip_in hu he).mp h))
  have ha : ∀ b ∈ C, k e ≠ b := fun b hb h => hn (h.symm ▸ (mem_inter.mp hb).1)
  have hi : (C.image (withColor (k e))).card = C.card := by
    apply card_image_iff.mpr
    intro x hx y hy hxy
    have heq := congrArg (partner (k e)) hxy
    simpa [withColor,ha x hx,ha y hy] using heq
  change t ≤ 2 * C.card at hc
  apply hs.pair (I := C.image (withColor (k e))) (by rwa [hi]) (card_pos.mp (by omega))
  intro j hj
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  obtain ⟨he',hb'⟩ := withColor_mem (ha b hb)
  obtain ⟨x,hx,h1,h2⟩ := neighbor_row hs hp hu htu (mem_inter.mp hb).1 hb'
  obtain ⟨y,hy,h3,h4⟩ := neighbor_row hs hp hv htv (mem_inter.mp hb).2 hb'
  have heq := label_tip (D := D) he he'
  rw [htip] at heq
  exact ⟨x,hx,y,hy,h1,h3,h2.trans (heq.symm.trans h4.symm)⟩

end
end RailBridge.FactorSwap
