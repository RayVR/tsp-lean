import TripleLines.Passage

/-!
# A join of two graphs with a reserve

Test the two sides with the same six label tuples.
Two different tuples on unchanged links save a complete unit of deficit.
If they all agree, each side can charge its pin differences to changed links.
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V W E F I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype I]
    {g : E ⊕ I → V × V} {p : Fin 3 → E ⊕ I → Bool}
    {h : F → W × W} {a : I → W × W} {r : Fin 3 → F → Bool}
variable {Y : Type} [DecidableEq Y]

theorem test_changes {k : E → V × V} {q : Fin 3 → E → Bool}
    (ht : Spare k q) (f : Fin 3 × Bool → V → Y)
    (hf : ∀ i e, e ∈ color (q i.1) i.2 → f i (k e).1 = f i (k e).2) :
    (∑ i, deficit (f i)) = 0 ∨ 2 * (∑ i, deficit (f i)) + 4 ≤
      (changes k (fun v i => f i v)).card := by
  apply ht
  intro i e he
  rcases he with he|he
  · exact hf i e he
  have h : (fun i => f i (k e).1) = (fun i => f i (k e).2) := by
    simpa [changes] using he
  exact congrFun h i

/-- Each label in the intersection reduces the count in the union. -/
private theorem common_count (f : V ⊕ W → Y) (v : V) (w : W) (he : f (.inl v) = f (.inr w)) :
    deficit f ≤ deficit (f ∘ Sum.inl) + deficit (f ∘ Sum.inr) ∧
    (∀ x y, f (.inl x) = f (.inr y) → f (.inl x) ≠ f (.inl v) →
      deficit f + 1 ≤ deficit (f ∘ Sum.inl) + deficit (f ∘ Sum.inr) ∧
      (deficit f + 1 = deficit (f ∘ Sum.inl) + deficit (f ∘ Sum.inr) →
        ∀ u t, f (.inl u) = f (.inr t) → f (.inl u) = f (.inl v) ∨ f (.inl u) = f (.inl x))) := by
  let A := univ.image (f ∘ Sum.inl)
  let B := univ.image (f ∘ Sum.inr)
  have hh : univ.image f = A ∪ B := by
    ext y
    simp only [A,B,mem_image,mem_univ,true_and,mem_union,Function.comp_apply]
    constructor
    · rintro ⟨x|x,rfl⟩
      · exact .inl ⟨x,rfl⟩
      exact .inr ⟨x,rfl⟩
    rintro (⟨x,rfl⟩|⟨x,rfl⟩)
    · exact ⟨.inl x,rfl⟩
    exact ⟨.inr x,rfl⟩
  have hm (x y) (hxy : f (.inl x) = f (.inr y)) : f (.inl x) ∈ A ∩ B :=
    mem_inter.mpr ⟨mem_image_of_mem (f ∘ Sum.inl) (mem_univ x),
      hxy.symm ▸ (show f (.inr y) ∈ B from mem_image_of_mem (f ∘ Sum.inr) (mem_univ y))⟩
  have hp := hm v w he
  have hn := card_pos.mpr (show (A ∩ B).Nonempty from ⟨_,hp⟩)
  have hl := card_union_add_card_inter A B
  have ha := card_le_card (show A ∩ B ⊆ A from inter_subset_left)
  have hb := card_le_card (show A ∩ B ⊆ B from inter_subset_right)
  have hu := card_le_card (show A ⊆ A ∪ B from subset_union_left)
  simp only [deficit,hh]
  change (A ∪ B).card - 1 ≤ A.card - 1 + (B.card - 1) ∧
    (∀ x y, f (.inl x) = f (.inr y) → f (.inl x) ≠ f (.inl v) →
      (A ∪ B).card - 1 + 1 ≤ A.card - 1 + (B.card - 1) ∧
      ((A ∪ B).card - 1 + 1 = A.card - 1 + (B.card - 1) →
        ∀ u t, f (.inl u) = f (.inr t) → f (.inl u) = f (.inl v) ∨ f (.inl u) = f (.inl x)))
  refine ⟨by omega,fun x y hxy hne => ?_⟩
  have ht : 1 < (A ∩ B).card := one_lt_card.mpr ⟨_,hm x y hxy,_,hp,hne⟩
  refine ⟨by omega,fun heq u t hut => ?_⟩
  have hsub : ({f (.inl v),f (.inl x)} : Finset Y) ⊆ A ∩ B := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hp
    rw [mem_singleton.mp hz]
    exact hm x y hxy
  have he' := eq_of_subset_of_card_le hsub (by
    rw [card_pair (Ne.symm hne)]
    omega)
  have := hm u t hut
  rwa [← he',mem_insert,mem_singleton] at this

private theorem count_default (f : V ⊕ W → Y) :
    deficit f ≤ deficit (f ∘ Sum.inl) + deficit (f ∘ Sum.inr) + 1 := by
  have h : univ.image f ⊆ univ.image (f ∘ Sum.inl) ∪ univ.image (f ∘ Sum.inr) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    cases x with
    | inl u => exact mem_union_left _ (mem_image_of_mem (f ∘ Sum.inl) (mem_univ u))
    | inr u => exact mem_union_right _ (mem_image_of_mem (f ∘ Sum.inr) (mem_univ u))
  have hc := (card_le_card h).trans (card_union_le _ _)
  unfold deficit
  omega

/-- An unchanged link has equal label tuples at its two ends. -/
def ends (g : E ⊕ I → V × V) (a : I → W × W) (u : I × Bool) : (V ⊕ W) × (V ⊕ W) :=
  (.inl (side (g (.inr u.1)) u.2),.inr (side (a u.1) u.2))

omit [Fintype V] [Fintype W] [Fintype E] in
private theorem pin_price (g : E ⊕ I → V × V) (a : I → W × W) (f : V ⊕ W → Y)
    (e : I × Bool) (he : f (ends g a e).1 = f (ends g a e).2)
    (hs : ∀ u v, f (ends g a u).1 = f (ends g a u).2 →
      f (ends g a v).1 = f (ends g a v).2 → f (ends g a u).1 = f (ends g a v).1) :
    (changes (g ∘ Sum.inr) (f ∘ Sum.inl)).card ≤ (changes (ends g a) f).card ∧
    (changes a (f ∘ Sum.inr)).card ≤ (changes (ends g a) f).card ∧
    ((changes (g ∘ Sum.inr) (f ∘ Sum.inl)).card = (changes (ends g a) f).card →
      ∃ y, ∀ i, f (.inl (g (.inr i)).1) = y ∨ f (.inl (g (.inr i)).2) = y) := by
  have hb (i) (hf : f (ends g a (i,false)).1 = f (ends g a (i,false)).2)
      (ht : f (ends g a (i,true)).1 = f (ends g a (i,true)).2) :
      f (.inl (g (.inr i)).1) = f (.inl (g (.inr i)).2) ∧
      f (.inr (a i).1) = f (.inr (a i).2) := by
    have hh := hs _ _ hf ht
    exact ⟨hh,hf.symm.trans (hh.trans ht)⟩
  classical
  let U := (changes (ends g a) f).image Prod.fst
  have hfree (i) (hi : i ∉ U) (b) : f (ends g a (i,b)).1 = f (ends g a (i,b)).2 := by
    by_contra hn
    exact hi (mem_image.mpr ⟨(i,b),mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩)
  have hu : U.card ≤ (changes (ends g a) f).card := card_image_le
  have hm : changes (g ∘ Sum.inr) (f ∘ Sum.inl) ⊆ U := by
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (hb i (hfree i hn false) (hfree i hn true)).1
  refine ⟨(card_le_card hm).trans hu,?_,?_⟩
  · refine (card_le_card ?_).trans hu
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (hb i (hfree i hn false) (hfree i hn true)).2
  intro hcard
  have hU := card_le_card hm
  have hi : Set.InjOn Prod.fst (↑(changes (ends g a) f) : Set (I × Bool)) :=
    card_image_iff.mp (show U.card = _ by omega)
  refine ⟨f (ends g a e).1,fun i => ?_⟩
  by_cases h : f (ends g a (i,false)).1 = f (ends g a (i,false)).2
  · exact .inl (hs _ _ h he)
  right
  apply hs (i,true) e _ he
  by_contra hn
  have hx : (i,true) = (i,false) :=
    hi (mem_filter.mpr ⟨mem_univ _,hn⟩) (mem_filter.mpr ⟨mem_univ _,h⟩) rfl
  simp at hx

private theorem positive_side (f : V → Y) {x y} (hx : f x ≠ f y) :
    0 < deficit f := by
  have h : 1 < (univ.image f).card := one_lt_card.mpr ⟨_,mem_image_of_mem f (mem_univ _),
    _,mem_image_of_mem f (mem_univ _),hx⟩
  unfold deficit
  omega

private theorem distinct_links (f : Fin 3 × Bool → V ⊕ W → Y)
    (x y : V) (s t : W) (hx : ∀ i, f i (.inl x) = f i (.inr s))
    (hy : ∀ i, f i (.inl y) = f i (.inr t)) (hd : ∃ i, f i (.inl y) ≠ f i (.inl x)) :
    0 < ∑ i, deficit (f i ∘ Sum.inl) ∧ 0 < ∑ i, deficit (f i ∘ Sum.inr) ∧
    (∑ i, deficit (f i)) + 1 ≤
      (∑ i, deficit (f i ∘ Sum.inl)) + (∑ i, deficit (f i ∘ Sum.inr)) ∧
    ((∑ i, deficit (f i)) + 1 =
      (∑ i, deficit (f i ∘ Sum.inl)) + (∑ i, deficit (f i ∘ Sum.inr)) →
      ∀ u v, (∀ i, f i (.inl u) = f i (.inr v)) →
        (∀ i, f i (.inl u) = f i (.inl x)) ∨ (∀ i, f i (.inl u) = f i (.inl y))) := by
  obtain ⟨j,hj⟩ := hd
  have hu := positive_side (f j ∘ Sum.inl) (x := y) (y := x) hj
  have hv := positive_side (f j ∘ Sum.inr) (x := t) (y := s)
    (show f j (.inr t) ≠ f j (.inr s) by rwa [← hx,← hy])
  refine ⟨hu.trans_le (single_le_sum (f := fun i => deficit (f i ∘ Sum.inl))
    (fun _ _ => Nat.zero_le _) (mem_univ j)),
    hv.trans_le (single_le_sum (f := fun i => deficit (f i ∘ Sum.inr))
    (fun _ _ => Nat.zero_le _) (mem_univ j)),?_⟩
  have hj' := (common_count (f j) x s (hx j)).2 y t (hy j) hj
  have h (i) (_ : i ∈ univ) : deficit (f i) + (if j = i then 1 else 0) ≤
      deficit (f i ∘ Sum.inl) + deficit (f i ∘ Sum.inr) := by
    by_cases hji : j = i
    · subst i
      rw [if_pos rfl]
      exact hj'.1
    rw [if_neg hji,add_zero]
    exact (common_count _ x s (hx i)).1
  constructor
  · simpa only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] using sum_le_sum h
  intro heq u v huv
  have he := (sum_eq_sum_iff_of_le h).mp (by
    simpa only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] using heq)
  have hall (i) (hi : j ≠ i) (z : V) (w : W) (hz : f i (.inl z) = f i (.inr w)) :
      f i (.inl z) = f i (.inl x) := by
    have he' := he i (mem_univ _)
    rw [if_neg hi,add_zero] at he'
    by_contra hn
    have := ((common_count _ x s (hx i)).2 z w hz hn).1
    omega
  have hjj := he j (mem_univ _)
  rw [if_pos rfl] at hjj
  rcases hj'.2 hjj u v (huv j) with hjx|hjy
  · left
    intro i
    by_cases hji : j = i
    · subst i; exact hjx
    exact hall i hji u v (huv i)
  right
  intro i
  by_cases hji : j = i
  · subst i; exact hjy
  exact (hall i hji u v (huv i)).trans (hall i hji y t (hy i)).symm

private theorem one_missing (f : Fin 3 × Bool → V ⊕ W → Y) (j : Fin 3 × Bool)
    (hm : ∀ i, i ≠ j → ∃ x y, f i (.inl x) = f i (.inr y)) :
    (∑ i, deficit (f i)) ≤
      (∑ i, deficit (f i ∘ Sum.inl)) + (∑ i, deficit (f i ∘ Sum.inr)) + 1 := by
  have h (i) : deficit (f i) ≤ deficit (f i ∘ Sum.inl) + deficit (f i ∘ Sum.inr) +
      (if j = i then 1 else 0) := by
    by_cases he : j = i
    · rw [if_pos he]
      exact count_default _
    obtain ⟨x,y,hxy⟩ := hm i (Ne.symm he)
    rw [if_neg he,add_zero]
    exact (common_count _ x y hxy).1
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] using
    (sum_le_sum (s := univ) (fun i _ => h i))

omit [Fintype E] in
theorem join_count (hi : Fintype.card I = 3) (g : E ⊕ I → V × V) (a : I → W × W)
    (f : Fin 3 × Bool → V ⊕ W → Y)
    (hm : ∃ j, ∀ i, i ≠ j → ∃ x y, f i (.inl x) = f i (.inr y)) :
    let c (x) i := f i x
    let A := ∑ i, deficit (f i ∘ Sum.inl)
    let B := ∑ i, deficit (f i ∘ Sum.inr)
    let D := ∑ i, deficit (f i)
    let X := (changes (g ∘ Sum.inr) (c ∘ Sum.inl)).card
    let Y := (changes a (c ∘ Sum.inr)).card
    let L := (changes (ends g a) c).card
    (D ≤ A + B ∧ X ≤ L ∧ Y ≤ L ∧ (X = L →
      ∃ y, ∀ i, c (.inl (g (.inr i)).1) = y ∨ c (.inl (g (.inr i)).2) = y)) ∨
    (0 < A ∧ 0 < B ∧ D + 1 ≤ A + B ∧
      (D + 1 = A + B → ∃ y z, y ≠ z ∧ ∀ e, c (ends g a e).1 = c (ends g a e).2 →
        c (ends g a e).1 = y ∨ c (ends g a e).1 = z)) ∨
    (L = 6 ∧ D ≤ A + B + 1) := by
  intro c A B D X Y' L
  let l (e : I × Bool) := side (g (.inr e.1)) e.2
  let r (e : I × Bool) := side (a e.1) e.2
  by_cases he : ∃ e, c (ends g a e).1 = c (ends g a e).2
  · obtain ⟨e,he⟩ := he
    have hc (i) : f i (.inl (l e)) = f i (.inr (r e)) := congrFun he i
    by_cases hs : ∀ x y, c (ends g a x).1 = c (ends g a x).2 →
        c (ends g a y).1 = c (ends g a y).2 → c (ends g a x).1 = c (ends g a y).1
    · have hd := sum_le_sum (s := univ) (fun i _ => (common_count _ _ _ (hc i)).1)
      rw [sum_add_distrib] at hd
      exact .inl ⟨hd,pin_price g a c e he hs⟩
    push_neg at hs
    obtain ⟨z,w,hz,hw,hn⟩ := hs
    have hd : ∃ i, f i (.inl (l w)) ≠ f i (.inl (l z)) := by
      exact not_forall.mp (fun hh => hn (funext fun i => (hh i).symm))
    obtain ⟨ha,hb,hc,ht⟩ := distinct_links f (l z) (l w) (r z) (r w) (congrFun hz) (congrFun hw) hd
    refine .inr (.inl ⟨ha,hb,hc,fun heq => ⟨_,_,hn,fun x hx => ?_⟩⟩)
    exact (ht heq (l x) (r x) (congrFun hx)).imp funext funext
  right
  right
  refine ⟨?_,?_⟩
  · push_neg at he
    change (changes (ends g a) c).card = 6
    simp [changes,he,Fintype.card_prod,hi]
  obtain ⟨j,hj⟩ := hm
  exact one_missing f j hj

omit [Fintype E] in
private theorem join_price (hi : Fintype.card I = 3) (g : E ⊕ I → V × V) (a : I → W × W)
    (f : Fin 3 × Bool → V ⊕ W → Y) (u v : ℕ)
    (hu : (∑ i, deficit (f i ∘ Sum.inl)) = 0 ∨ 2 * (∑ i, deficit (f i ∘ Sum.inl)) + 4 ≤
      u + (changes (g ∘ Sum.inr) (fun x i => f i (.inl x))).card)
    (hv : (∑ i, deficit (f i ∘ Sum.inr)) = 0 ∨ 2 * (∑ i, deficit (f i ∘ Sum.inr)) + 4 ≤
      v + (changes a (fun x i => f i (.inr x))).card)
    (hm : ∃ j, ∀ i, i ≠ j → ∃ x y, f i (.inl x) = f i (.inr y)) :
    (∑ i, deficit (f i)) = 0 ∨ 2 * (∑ i, deficit (f i)) + 4 ≤
      u + v + (changes (ends g a) (fun x i => f i x)).card := by
  have hl : (changes (g ∘ Sum.inr) (fun x i => f i (.inl x))).card ≤ 3 :=
    (card_le_univ _).trans_eq hi
  have hr : (changes a (fun x i => f i (.inr x))).card ≤ 3 := (card_le_univ _).trans_eq hi
  have hh := join_count hi g a f hm
  dsimp only [Function.comp_apply,Function.comp_def] at hh hu hv hl hr
  rcases hh with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_⟩ <;> omega

/-- A row only has to connect each active pair in the joined graph.
The other components can stay separate. At most one row can miss all links. -/
theorem Spare.join (ht : Spare g p)
    (hb : Spare (Sum.elim h a) (fun j => Sum.elim (r j) (ports p j)))
    (hi : Fintype.card I = 3)
    (ho : ∃ j : Fin 3 × Bool, ∀ i : Fin 3 × Bool, i ≠ j → (color (ports p i.1) i.2).Nonempty)
    (hp : ∀ {Z : Type} (i : Fin 3 × Bool) (f : V ⊕ W → Z),
      Flat (extend g h a) (color (extendRows p r i.1) i.2) f →
      ∀ k ∈ color (ports p i.1) i.2, f (.inl (g (.inr k)).1) = f (.inl (g (.inr k)).2)) :
    Spare (extend g h a) (extendRows p r) := by
  classical
  intro Z _ P f hf
  let c (x) i := f i x
  have flat (i) : Flat (extend g h a) (color (extendRows p r i.1) i.2) (f i) :=
    fun e he => hf i e (Or.inl he)
  have hl (i : Fin 3 × Bool) (k : I) (b : Bool) (hk : k ∈ color (ports p i.1) i.2) :
      f i (.inl (side (g (.inr k)) b)) = f i (.inr (side (a k) b)) :=
    flat i (.inr (.inl (k,b))) (by simpa [color,extendRows,ports] using hk)
  have hu := test_changes ht (fun i => f i ∘ Sum.inl) (by
    rintro i (e|k) he
    · exact flat i (.inl e) (by simpa [color,extendRows] using he)
    exact hp i _ (flat i) k (by simpa [color,ports] using he))
  have hv := test_changes (E := F ⊕ I) (V := W) (k := Sum.elim h a)
    (q := fun j => Sum.elim (r j) (ports p j)) hb (fun i => f i ∘ Sum.inr) (by
    rintro i (e|k) he
    · exact flat i (.inr (.inr e)) (by simpa [color,extendRows] using he)
    have hk : k ∈ color (ports p i.1) i.2 := by simpa [color] using he
    exact (hl i k false hk).symm.trans ((hp i _ (flat i) k hk).trans (hl i k true hk)))
  let u := (changes (g ∘ Sum.inl) (c ∘ Sum.inl)).card
  let v := (changes h (c ∘ Sum.inr)).card
  have hs : changes (extend g h a) c ⊆ P := by
    intro e he
    by_contra hn
    exact (mem_filter.mp he).2 (funext fun i => hf i e (Or.inr hn))
  have ht' : u + v + (changes (ends g a) c).card ≤ P.card := by
    refine le_trans (le_of_eq ?_) (card_le_card hs)
    simp only [u,v,changes,card_filter,Fintype.sum_sum_type,ends,extend,Function.comp_apply]
    omega
  have hprice := join_price hi g a f u v (by
    simpa only [u,c,changes,card_filter,Fintype.sum_sum_type,Function.comp_apply] using hu) (by
    simpa only [v,c,changes,card_filter,Fintype.sum_sum_type,Function.comp_apply,
      Sum.elim_inl,Sum.elim_inr] using hv) (by
    obtain ⟨j,hj⟩ := ho
    refine ⟨j,fun i hi => ?_⟩
    obtain ⟨k,hk⟩ := hj i hi
    exact ⟨_,_,hl i k false hk⟩)
  exact hprice.imp_right fun h' => h'.trans ht'

#print axioms Spare.join

theorem join_even (ht : SixRows g p)
    (hb : SixRows (Sum.elim h a) (fun j => Sum.elim (r j) (ports p j)))
    (j : Fin 3) (b : Bool) : EvenState (extend g h a) (color (extendRows p r j) b) := by
  intro f
  rw [expand_sum]
  have hs := ht.even j b (f ∘ Sum.inl)
  have hv := hb.even j b (f ∘ Sum.inr)
  refine (congrArg₂ (· + ·) hs ?_).trans (zero_add _)
  simpa only [color,sum_filter,Fintype.sum_sum_type,Function.comp_apply,Sum.elim_inl,
    Sum.elim_inr] using hv

/-- Remove the three corresponding edges in each graph and join their ends.
The parity comes from addition on the two sides. -/
theorem SixRows.join (ht : SixRows g p)
    (hb : SixRows (Sum.elim h a) (fun j => Sum.elim (r j) (ports p j)))
    (hi : Fintype.card I = 3)
    (ho : ∃ j : Fin 3 × Bool, ∀ i : Fin 3 × Bool, i ≠ j → (color (ports p i.1) i.2).Nonempty)
    (hp : ∀ {Z : Type} (i : Fin 3 × Bool) (f : V ⊕ W → Z),
      Flat (PairRank.extend g h a) (color (extendRows p r i.1) i.2) f →
      ∀ k ∈ color (ports p i.1) i.2, f (.inl (g (.inr k)).1) = f (.inl (g (.inr k)).2)) :
    SixRows (PairRank.extend g h a) (extendRows p r) := by
  exact ⟨join_even ht hb,Spare.join (h := h) (a := a) (r := r) ht.budget hb.budget hi ho hp⟩

#print axioms SixRows.join

end
end RailBridge.PairRank
