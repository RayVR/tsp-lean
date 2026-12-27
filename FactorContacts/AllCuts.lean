import FactorContacts.ExtraCut
import FactorContacts.LabelRank

/-!
# Aggregate the cut estimates

Use the extensions in one fifth of the estimate for the last partition.
A vertex with no contacts pays for its edges to vertices with one contact.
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

private theorem transpose (hl : ∀ e, (g e).1 ≠ (g e).2) (L : Finset V)
    (D : Finset E) (k : E → Fin 4) :
    ∑ v ∈ attached g D k L, (portsTo g (noContact g L) v).card ≤
      ∑ v ∈ noContact g L, (portsTo g (oneContact g L) v).card := by
  rw [external_ports hl (no_single g L).symm,inter_comm,← external_ports hl (no_single g L)]
  exact sum_le_sum_of_subset (filter_subset _ _)

private theorem maps_to (hs : Separated L (labels g D k) 2 f) (hp : Proper g k)
    (v) (hv : v ∈ attached g D k L) : tag g L f v ∈ L.image f := by
  obtain ⟨hn,hc,_⟩ := in_attached.mp hv
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (portsTo g L v).card by omega)
  exact mem_image.mpr ⟨_,tip_large hn he,hs.agree hp hn (.inr hc.le) he⟩

theorem Separated.added_cuts (hs : Separated (large g D) (labels g D k) 2 f)
    (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card) :
    let L := large g D
    8 * (L.image f).card + (∑ v ∈ attached g D k L, credit g D k L v) ≤
      8 + (border g (reach g L 2)).card + (∑ _v ∈ attached g D k L, 7) +
      ∑ v ∈ noContact g L, (portsTo g (oneContact g L) v).card := by
  let L := large g D
  have he := hs.region_lower h8 (by decide) (extraRegion g D k L f)
    (extra_disjoint g D k L f)
  have hc := sum_le_sum (s := L.image f) fun B _ => extra_cut hs hg hp hl B
  have ht := region_total hs hp hl le_rfl (by decide)
  have hu := transpose hl L D k
  rw [sum_add_distrib,sum_add_distrib] at hc
  unfold extraRegion at hc he
  rw [sum_fiberwise_of_maps_to (maps_to hs hp),sum_fiberwise_of_maps_to (maps_to hs hp),
    sum_add_distrib (s := attached g D k L)] at hc
  dsimp only
  unfold L at *
  omega

def cost8 (p h d z : ℕ) : ℕ :=
  3 * upperCost p + 8 * sideCost 2 p + 22 * lowCost p h +
    (if p = 1 ∧ 2 ≤ z then 42 else 0) + if p = 0 then 6*d else 0

def saving8 (p h r z : ℕ) : ℕ :=
  48 * linkSaving p r + if p = 1 ∧ 2 ≤ z then 6 * (2*(1+h) + 2*z) else 0

def vertexCost (g : E → V × V) (D : Finset E) (k : E → Fin 4) (L : Finset V) (v : V) :=
  cost8 (portsTo g L v).card (portsTo g (near g L 2) v).card (portsTo g (oneContact g L) v).card
    (missed g D k L v).card

def vertexSaving (g : E → V × V) (D : Finset E) (k : E → Fin 4) (L : Finset V) (v : V) :=
  saving8 (portsTo g L v).card (portsTo g (near g L 2) v).card (links g L k v).card
    (missed g D k L v).card

theorem extended_rank (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card) (D : Finset E) :
    let L := large g D
    240 * metCount g D k + (∑ v ∈ Lᶜ, vertexSaving g D k L v) ≤
      720 * largeCount g D + 720 + ∑ v ∈ Lᶜ, vertexCost g D k L v := by
  let L := large g D
  obtain ⟨d,hd,hb⟩ := last_partition hg hp hl h8 D
  have hc := hd.added_cuts hg hp hl h8
  have ht := hd.region_cuts hg hp hl h8 le_rfl (by decide)
  have hr := hd.linkSavings hp
  have hu := reach_bound hg hl L 2
  have hv := low_bound hl L
  have ha : attached g D k L =
      Lᶜ.filter fun v => (portsTo g L v).card = 1 ∧ 2 ≤ (missed g D k L v).card := by
    ext
    simp only [in_attached,mem_filter,mem_compl]
  change 8 * (L.image d).card + (∑ v ∈ attached g D k L, credit g D k L v) ≤
      8 + (border g (reach g L 2)).card + (∑ _v ∈ attached g D k L, 7) +
      ∑ v ∈ noContact g L, (portsTo g (oneContact g L) v).card at hc
  rw [ha,sum_const,smul_eq_mul] at hc
  dsimp only
  simp only [vertexCost,vertexSaving,saving8,cost8,sum_add_distrib,← mul_sum,
    ← sum_filter,sum_const,smul_eq_mul]
  simp only [credit,noContact,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hc
  unfold L at *
  omega

#print axioms extended_rank

end
end RailBridge.FactorSwap
