import FactorContacts.Boundary
import FactorContacts.RegionCuts

/-!
# Outside vertices with three edges to one region

Suppose a vertex has exactly one contact with the large parts.
Two more edges to vertices with that contact color can pay for a cut reduction.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}

/-- Edges to the added vertices with a common contact color. -/
def links (g : E → V × V) (L : Finset V) (k : E → Fin 4) (v : V) :=
  (portsTo g (near g L 2) v).filter fun e =>
    0 < (contact g L k v ∩ contact g L k (tip g v e)).card

def linkSaving (p r : ℕ) : ℕ := if p = 1 ∧ 2 ≤ r then 1 else 0

private theorem linkSaving_in (hs : Separated L (labels g D k) 2 f) (hp : Proper g k)
    (hv : v ∉ L) (hc : (portsTo g L v).card = 1) (hr : 2 ≤ (links g L k v).card) :
    v ∈ additions g (reach g L 2) (region g L 2 f (tag g L f v)) := by
  let R := region g L 2 f (tag g L f v)
  have ho : v ∉ reach g L 2 := outside_reach.mpr ⟨hv,by omega⟩
  have hn : v ∉ near g L 2 := fun h => ho (mem_union_right _ h)
  have hout : v ∉ R := fun h => ho (in_region.mp h).1
  have hi : portsTo g L v ∪ links g L k v ⊆ portsTo g R v := by
    intro e he
    rcases mem_union.mp he with h|h
    · have ht := tip_large hv h
      have he' := (mem_inter.mp h).2
      exact mem_inter.mpr ⟨(tip_in hout he').mpr
        ((in_inner ht).mpr (hs.agree hp hv (.inr hc.le) h)),he'⟩
    obtain ⟨h,hc'⟩ := mem_filter.mp h
    have ht := tip_large hn h
    have he' := (mem_inter.mp h).2
    have heq := hs.across hp hv (in_near.mp ht).1 he' rfl (.inr hc.le)
      (.inl (in_near.mp ht).2) (by decide) (by omega)
    exact mem_inter.mpr ⟨(tip_in hout he').mpr
      (in_region.mpr ⟨mem_union_right _ ht,heq.symm⟩),he'⟩
  have hd : Disjoint (portsTo g L v) (links g L k v) :=
    (disjoint_ports (near_disjoint g L 2) hv hn).mono_right (filter_subset _ _)
  apply mem_filter.mpr
  refine ⟨mem_compl.mpr ho,le_trans ?_ (card_le_card hi)⟩
  rw [card_union_of_disjoint hd]
  omega

theorem Separated.linkSavings (hs : Separated L (labels g D k) 2 f) (hp : Proper g k) :
    ∑ v ∈ Lᶜ, linkSaving (portsTo g L v).card (links g L k v).card ≤
      ∑ B ∈ L.image f, (additions g (reach g L 2) (region g L 2 f B)).card := by
  unfold linkSaving
  rw [← card_filter]
  apply le_trans _ (card_biUnion_le (s := L.image f)
    (t := fun B => additions g (reach g L 2) (region g L 2 f B)))
  apply card_le_card
  intro v hv
  obtain ⟨hv,hc,hr⟩ := mem_filter.mp hv
  have hn := mem_compl.mp hv
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (portsTo g L v).card by omega)
  have hb : tag g L f v ∈ L.image f :=
    mem_image.mpr ⟨_,tip_large hn he,hs.agree hp hn (.inr hc.le) he⟩
  exact mem_biUnion.mpr ⟨_,hb,linkSaving_in hs hp hn hc hr⟩

end
end RailBridge.FactorSwap
