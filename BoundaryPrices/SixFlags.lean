import BoundaryPrices.Local
import BoundaryTolls

/-!
# Exact prices for two local menus at a six-edge cut

Each state has an arbitrary set of local actions. The joint law can vary.
Both sides supply parity and visibility. No global completion is necessary as input.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {I J X Y : Type} {f : X → Row E} {h : Y → Row E}

/-- A nonempty even trace on four active ends is a split into two pairs.
The anchor selects the pair that represents this split. -/
def splitAt (g : E → V × V) (u : V) (S : Finset V) (b : Bool) (A : Finset E)
    (o : E) (r : X → Row E) (i : X) (k : ↥((A.erase o).powersetCard 2)) : Prop :=
  Trace g u S ((r i).edges b) A o k.val

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem three_splits (ha : A.card = 4) (ho : o ∈ A) :
    Fintype.card ↥((A.erase o).powersetCard 2) = 3 := by
  rw [Fintype.card_coe,card_powersetCard,card_erase_of_mem ho,ha]
  decide

private theorem trace_even {r : Row E} (hu : u ∉ S) (hl : Local g u S r)
    (ha : color r.x b ∩ border g S = A) (T) (ht : Trace g u S (r.edges b) A o T) :
    Even T.card := by
  have hv := ht.even_own hu (hl.1 b) subset_union_left (by rw [ha])
  rwa [ha,inter_eq_left.mpr ht.1] at hv

omit [Fintype V] [Fintype E] in
private theorem split_size (k : ↥((A.erase o).powersetCard 2)) :
    k.val.card = 2 := (mem_powersetCard.mp k.property).2

omit [Fintype V] [Fintype E] in
private theorem split_nonempty (k : ↥((A.erase o).powersetCard 2)) :
    k.val ≠ ∅ := card_pos.mp (show 0 < k.val.card by rw [split_size]; decide) |>.ne_empty

/-- For a clean cut with counts four and two, only the splits of the larger color can clash. -/
theorem six_split_iff (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d) (i : X) (j : Y) :
    Valid g u (glue g S (f i) (h j)) ↔
      Join.Compatible (splitAt g u S b A o f) (splitAt g u Sᶜ b A o h) i j := by
  let B (a) := color d.x a ∩ border g S
  have hb : B b = A := ha
  have hs : (B (!b)).card = 2 := by
    have ht := color_count g S d.x b
    rw [ha,h4,hd.1] at ht
    unfold B
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B (!b)).card by omega)
  let p (a : Bool) := if a = b then o else v
  have hp (a) : p a ∈ B a := by
    rcases (show ∀ a b : Bool, a = b ∨ a = !b by decide) a b with rfl|rfl
    · simp [p,hb,ho]
    simpa [p] using hv
  have he (a) : active g u S ((h j).edges a) = B a :=
    ((hr j).2.active a).trans (active_of_clean hd.2.2 hd.2.1 a)
  rw [local_iff_fits (hl i).1 ((hl i).2.trans (hr j).2.symm) (hr j).1 he hp]
  constructor
  · intro H k h1 h2
    have H' := H b
    rw [hb,show p b = o from if_pos rfl] at H'
    exact split_nonempty k (H' _ h1 h2)
  intro H a
  rcases (show ∀ a b : Bool, a = b ∨ a = !b by decide) a b with rfl|rfl
  · rw [hb,show p _ = o from if_pos rfl]
    intro T ht ht'
    by_contra hn
    have hev := trace_even hu (hl i).1 (((hl i).2.own _).trans ha) _ ht
    have hT := mem_powersetCard.mpr (And.intro ht.erase_subset (ht.pair ho h4.le hev hn))
    exact H ⟨T,hT⟩ ht ht'
  intro T ht _
  have hev := trace_even hu (hl i).1 ((hl i).2.own _) _ ht
  have hsize := card_le_card ht.erase_subset
  rw [card_erase_of_mem (hp _),hs] at hsize
  obtain ⟨k,hk⟩ := hev
  exact card_eq_zero.mp (by omega)

#print axioms three_splits
#print axioms six_split_iff

/-- All repair edges on the cut belong to the exterior bill. -/
def outsideBill (g : E → V × V) (S : Finset V) (w : E → ℝ)
    (C : V → (E → Bool) → ℝ) (s : Row E) :=
  6 * (∑ e ∈ s.H \ inside g S, w e) + ∑ v ∈ Sᶜ, C v s.x

theorem split_unique (hu : u ∉ S) (ha : color d.x b ∩ border g S = A)
    (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (i : X) (k k') (hk : splitAt g u S b A o f i k) (hk' : splitAt g u S b A o f i k') :
    k = k' :=
  Subtype.ext (trace_unique ho h4.le (trace_even hu (hl i).1 (((hl i).2.own b).trans ha))
    hk hk' (split_nonempty k) (split_nonempty k'))

omit [Fintype V] in
theorem split_all (h4 : A.card = 4) (ho : o ∈ A)
    (j : Y) (k k') (hk : splitAt g u S b A o h j k) (hk' : splitAt g u S b A o h j k')
    (hn : k ≠ k') (t) : splitAt g u S b A o h j t :=
  trace_all_pairs ho h4 hk hk' (split_size k) (split_size k')
    (fun e => hn (Subtype.ext e)) _ (mem_powersetCard.mp t.property).1 (split_size t)

/-- A root with another color prevents a ban on all three splits.
Only local rows are necessary on the exterior. -/
theorem accepts_split [Nonempty X] (hg : Quartic g) (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (j : Y) (hn : ¬ star g u ⊆ color (h j).x b) :
    ¬ ∀ k, splitAt g u Sᶜ b A o h j k := by
  intro hall
  let i := Classical.arbitrary X
  let z := glue g S (f i) (h j)
  have hz : Parity g z.x := (hl i).1.parity ((hl i).2.trans (hr j).2.symm)
    (fun _ hv => (hr j).1.star_even (mem_compl.mpr hv))
  have hown : color z.x b ∩ border g S = A :=
    (((glue_same (r := f i)).trans (hr j).2).own b).trans ha
  have hsep : Separated g u S (z.edges b) A o := by
    intro T ht he
    obtain ⟨ha',ho',w,hw,hport⟩ := hall ⟨T,mem_powersetCard.mpr ⟨ht,he⟩⟩
    refine ⟨ha',ho',w,?_,hport⟩
    intro e hmem h1 h2
    exact hw e ((glue_outside b e (mem_inside.mpr ⟨h1,h2⟩)).mp hmem) h1 h2
  have he := hsep.root_edges ho h4 (even_color hz hg b) subset_union_left hown
    (fun e he => hd.2.2 e (mem_inter.mp (ha.symm ▸ he)).2)
  have hsub : star g u ⊆ color z.x b :=
    inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right ((hg.degree u).le.trans he))
  apply hn
  intro e he
  have hb := (mem_filter.mp (hsub he)).2
  exact mem_filter.mpr ⟨mem_univ _,(star_right hu e he).symm.trans hb⟩

#print axioms accepts_split

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Fintype I] [Fintype J]
    {p : I → ℝ} {q : J → ℝ} {l : X → I} {r : Y → J} {B : ℝ}

/-- The two prices test the cost of actual valid rows with prescribed state marginals. -/
theorem six_prices (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (w : E → ℝ) (C : V → (E → Bool) → ℝ) (hc : ∀ v, StarPrice (star g v) (C v))
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hs : Function.Surjective l) (ht : Function.Surjective r) :
    Pays p q l r (fun i j => Valid g u (glue g S (f i) (h j)))
      (fun i j => price w C (glue g S (f i) (h j))) B ↔
    ∀ k (t s : ℝ), 0 ≤ t → 0 ≤ s →
    mean p q
      (menu hs (fun i => bill g S w C (f i) + charge (splitAt g u S b A o f) k t s i))
      (menu ht (fun j => outsideBill g S w C (h j) - credit (splitAt g u Sᶜ b A o h) k t s j)) ≤ B := by
  haveI : Nonempty ↥((A.erase o).powersetCard 2) :=
    Fintype.card_pos_iff.mp (by rw [three_splits h4 ho]; decide)
  exact pays_iff_two hp hq he hs ht (split_unique hu ha h4 ho hl)
    (split_all h4 ho) (six_split_iff hu hd ha h4 ho hl hr)
    (fun i j _ => price_glue ((hl i).2.trans (hr j).2.symm) w C hc)

#print axioms six_prices

/-- With another color at the root only the price of one split is necessary. -/
theorem six_one_price (hg : Quartic g) (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hn : ∀ j, ¬ star g u ⊆ color (h j).x b)
    (w : E → ℝ) (C : V → (E → Bool) → ℝ) (hc : ∀ v, StarPrice (star g v) (C v))
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hs : Function.Surjective l) (ht : Function.Surjective r) :
    Pays p q l r (fun i j => Valid g u (glue g S (f i) (h j)))
      (fun i j => price w C (glue g S (f i) (h j))) B ↔
    ∀ k (s : ℝ), 0 ≤ s →
    mean p q
      (menu hs (fun i => bill g S w C (f i) + charge (splitAt g u S b A o f) k 0 s i))
      (menu ht (fun j => outsideBill g S w C (h j) - credit (splitAt g u Sᶜ b A o h) k 0 s j)) ≤ B := by
  haveI : Nonempty ↥((A.erase o).powersetCard 2) :=
    Fintype.card_pos_iff.mp (by rw [three_splits h4 ho]; decide)
  exact pays_iff_one hp hq he hs ht (split_unique hu ha h4 ho hl)
    (split_all h4 ho) (six_split_iff hu hd ha h4 ho hl hr)
    (fun i j _ => price_glue ((hl i).2.trans (hr j).2.symm) w C hc)
    (fun j => accepts_split hg hu hd ha h4 ho hl hr j (hn j))

#print axioms six_one_price

end
end RailBridge.ShorePrice
