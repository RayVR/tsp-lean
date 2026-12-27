import FactorContacts.VertexFee

/-!
# Four successive merges of groups

Start with the free components of size at least four.
Reduce the price of a group from three to two, then to 3/2 and one.
At each price the cut bound controls the remaining groups.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}

def largeCount (g : E → V × V) (D : Finset E) :=
  ((clusters g D univ).parts.filter fun A => 4 ≤ A.card).card

theorem large_image (g : E → V × V) (D : Finset E) :
    ((large g D).image (cell g D)).card = largeCount g D := by
  unfold largeCount
  congr 1
  ext A
  constructor
  · intro ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨cell_mem _ _ _,in_large.mp hv⟩
  intro ha
  obtain ⟨ha,h4⟩ := mem_filter.mp ha
  obtain ⟨v,hv⟩ := (mem_clusters.mp ha).1
  exact mem_image.mpr ⟨v,(part_large ha hv).mpr h4,(clusters g D univ).part_eq_of_mem ha hv⟩

theorem initial_bill (g : E → V × V) (D : Finset E) (k : E → Fin 4) :
    labelCount (large g D) (labels g D k) (cell g D) ≤ 6 * largeCount g D := by
  let L := large g D
  have h (i : Duo) :
      (L.image fun v => (cell g D v, labels g D k i v)).card ≤ (L.image (cell g D)).card := by
    rw [show L.image (cell g D) =
        (L.image fun v => (cell g D v, labels g D k i v)).image Prod.fst by
      rw [image_image]; rfl]
    apply (card_image_iff.mpr ?_).symm.le
    intro a ha b hb hh
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    change cell g D v = cell g D u at hh
    have hu : u ∈ cell g D v := hh.symm ▸ mem_cell _ _ _
    have hh' : u ∈ labels g D k i v :=
      ((cell_closed g (factor k i ∪ D) v).restrict subset_union_right).contains
        (mem_cell _ _ _) hu
    exact Prod.ext hh (cell_same hh').symm
  have hh := sum_le_sum (s := univ) fun i _ => h i
  unfold L at hh
  rw [sum_const,smul_eq_mul,card_univ,duo_card,large_image] at hh
  exact hh

omit [Fintype V] in
theorem final_bill (L : Finset V) (l : Duo → V → Finset V) (f : V → Finset V) :
    ∑ i, (L.image (l i)).card ≤ labelCount L l f := by
  refine sum_le_sum fun i _ => ?_
  have he : L.image (l i) = (L.image fun v => (f v,l i v)).image Prod.snd := by rw [image_image]; rfl
  rw [he]
  exact card_image_le

private theorem threshold_bound (hs : Separated (large g D) (labels g D k) t f)
    (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (ht : 2 ≤ t) (ht' : t ≤ 6) :
    8 * ((large g D).image f).card ≤
      8 + ∑ v ∈ (large g D)ᶜ, sideCost t (portsTo g (large g D) v).card := by
  have := hs.region_cuts hg hp hl h8 ht ht'
  have := reach_bound hg hl (large g D) t
  omega

def metCount (g : E → V × V) (D : Finset E) (k : E → Fin 4) :=
  ∑ i, ((large g D).image (labels g D k i)).card

def upperCost (p : ℕ) := 10 * sideCost 6 p + 5 * sideCost 4 p + 5 * sideCost 3 p

/-- Successive merges use three, two, three halves and one label
for each unit decrease in the number of groups. -/
theorem four_thresholds (g : E → V × V) (D : Finset E) (k : E → Fin 4) :
    let L := large g D
    let l := labels g D k
    ∃ a b c d, Separated L l 6 a ∧ Separated L l 4 b ∧ Separated L l 3 c ∧ Separated L l 2 d ∧
      2 * metCount g D k ≤ 6 * largeCount g D + 2 * (L.image a).card +
        (L.image b).card + (L.image c).card + 2 * (L.image d).card := by
  let L := large g D
  let l := labels g D k
  obtain ⟨a,ha,ha'⟩ := separate L l 6 (cell g D)
  obtain ⟨b,hb,hb'⟩ := separate L l 4 a
  obtain ⟨c,hc,hc'⟩ := separate L l 3 b
  obtain ⟨d,hd,hd'⟩ := separate L l 2 c
  have htel : 2 * metCount g D k ≤ 6 * largeCount g D + 2 * (L.image a).card +
      (L.image b).card + (L.image c).card + 2 * (L.image d).card := by
    have h1 : labelCount L l (cell g D) ≤ 6 * largeCount g D := initial_bill g D k
    have h2 : metCount g D k ≤ labelCount L l d := final_bill _ _ _
    have h3 : (L.image (cell g D)).card = largeCount g D := large_image g D
    omega
  exact ⟨a,b,c,d,ha,hb,hc,hd,htel⟩

/-- Leave the threshold-two partition available for different estimates of its cost. -/
theorem last_partition (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card) (D : Finset E) :
    let L := large g D
    ∃ d, Separated L (labels g D k) 2 d ∧
      80 * metCount g D k ≤ 240 * largeCount g D + 160 + 80 * (L.image d).card +
        ∑ v ∈ Lᶜ, upperCost (portsTo g L v).card := by
  let L := large g D
  obtain ⟨a,b,c,d,ha,hb,hc,hd,htel⟩ := four_thresholds g D k
  have ha8 := threshold_bound ha hg hp hl h8 (by decide) le_rfl
  have hb8 := threshold_bound hb hg hp hl h8 (by decide) (by decide)
  have hc8 := threshold_bound hc hg hp hl h8 (by decide) (by decide)
  refine ⟨d,hd,?_⟩
  simp only [upperCost,sum_add_distrib,← mul_sum]
  unfold L at *
  omega

/-- A bound for all components that meet a large free part. -/
theorem label_rank (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card) (D : Finset E) :
    let L := large g D
    80 * metCount g D k +
      20 * (∑ v ∈ Lᶜ, linkSaving (portsTo g L v).card (links g L k v).card) ≤
      240 * largeCount g D + 240 +
      ∑ v ∈ Lᶜ, cutFee (portsTo g L v).card (portsTo g (near g L 2) v).card := by
  let L := large g D
  obtain ⟨d,hd,ht⟩ := last_partition hg hp hl h8 D
  simp only [upperCost,sum_add_distrib,← mul_sum] at ht
  have hd8 := hd.region_cuts hg hp hl h8 le_rfl (by decide)
  have hr := hd.linkSavings hp
  have hu := reach_bound hg hl L 2
  have hv := low_bound hl L
  dsimp only
  simp only [cutFee,sum_add_distrib,← mul_sum]
  unfold L at *
  omega

#print axioms label_rank

end
end RailBridge.FactorSwap
