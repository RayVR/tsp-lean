import CoreWalk

/-!
# Cut limit for one label class

A map `f` gives a vertex class `U` for a value `i`.
A map `h` divides the core vertices of `U` into classes with labels in `T`.
The two cut counts give a lower bound of `4 + 2 * T.card`.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private lemma inside_inter_border_congr {K A B : Finset V}
    (hAB : ∀ v ∈ K, v ∈ A ↔ v ∈ B) :
    inside g K ∩ border g A = inside g K ∩ border g B := by
  ext e
  simp only [mem_inter, mem_inside, mem_border]
  exact ⟨fun ⟨⟨h1, h2⟩, hb⟩ => ⟨⟨h1, h2⟩, by rwa [← hAB _ h1, ← hAB _ h2]⟩,
    fun ⟨⟨h1, h2⟩, hb⟩ => ⟨⟨h1, h2⟩, by rwa [hAB _ h1, hAB _ h2]⟩⟩

/-- Give a limit on the cut edges of a class `U` and its core classes. -/
theorem mixed_cell (K : Finset V) (r : V) (hr : r ∈ K)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (h6 : ∀ U : Finset V, (K ∩ U).Nonempty → ¬ K ⊆ U → 6 ≤ (border g U).card)
    (hL : ∀ U : Finset V, U.Nonempty → U ⊂ K → 4 ≤ (inside g K ∩ border g U).card)
    (f h : V → V) (i : V) (hi : i ∈ univ.image f) :
    let U := univ.filter fun v => f v = i
    let T := (K.filter fun v => f v = i).image h
    4 + 2 * T.card ≤ ((inside g K)ᶜ ∩ border g U).card +
      (∑ j ∈ T, (inside g K ∩ border g (K.filter fun v => (f v, h v) = (i, j))).card) +
      (if i = f r then 6 else 0) := by
  intro U T
  by_cases hT2 : 2 ≤ T.card
  · have hsum : ∑ _j ∈ T, 4 ≤
        ∑ j ∈ T, (inside g K ∩ border g (K.filter fun v => (f v, h v) = (i, j))).card := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
      obtain ⟨huK, hfu⟩ := mem_filter.mp hu
      obtain ⟨j', hj', hne'⟩ := exists_ne_of_one_lt_card (by omega : 1 < T.card) (h u)
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hj'
      have hwK : w ∈ K := (mem_filter.mp hw).1
      have hneS : (K.filter fun v => (f v, h v) = (i, h u)).Nonempty :=
        ⟨u, mem_filter.mpr ⟨huK, Prod.ext hfu rfl⟩⟩
      have hssS : (K.filter fun v => (f v, h v) = (i, h u)) ⊂ K :=
        Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ K, fun heq => by
          have hwS : w ∈ K.filter fun v => (f v, h v) = (i, h u) := heq.symm ▸ hwK
          exact hne' (congrArg Prod.snd (mem_filter.mp hwS).2)⟩
      exact hL _ hneS hssS
    rw [sum_const, smul_eq_mul, mul_comm] at hsum
    omega
  · by_cases hfr : i = f r
    · simp only [hfr, ↓reduceIte]
      omega
    · have hrU : r ∉ U := fun h => hfr (mem_filter.mp h).2.symm
      have hsplit : (border g U).card ≤
          ((inside g K)ᶜ ∩ border g U).card + (inside g K ∩ border g U).card :=
        (card_le_card fun e he => by
          by_cases hK : e ∈ inside g K
          · exact mem_union_right _ (mem_inter.mpr ⟨hK, he⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨mem_compl.mpr hK, he⟩)).trans
          (card_union_le _ _)
      by_cases hT0 : T = ∅
      · obtain ⟨u, -, hfu⟩ := mem_image.mp hi
        have hUne : U.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ u, hfu⟩⟩
        have hUnuniv : U ≠ univ := fun h => hrU (h.symm ▸ mem_univ r)
        have h4U : 4 ≤ (border g U).card := h4 U hUne hUnuniv
        have hzero : inside g K ∩ border g U = ∅ := by
          rw [inside_inter_border_congr (B := ∅) fun v hv => ?_]
          · ext e
            simp [mem_border]
          · simp only [not_mem_empty, iff_false]
            intro hvU
            have hhv : h v ∈ T := mem_image_of_mem h (mem_filter.mpr ⟨hv, (mem_filter.mp hvU).2⟩)
            simp [hT0] at hhv
        rw [hzero, card_empty, add_zero] at hsplit
        rw [hT0, card_empty]
        omega
      · have hT1 : T.card = 1 := by
          have hpos : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hT0)
          omega
        obtain ⟨j, hj⟩ := card_eq_one.mp hT1
        obtain ⟨u, hu, -⟩ := mem_image.mp (hj ▸ mem_singleton_self j)
        obtain ⟨huK, hfu⟩ := mem_filter.mp hu
        have hKU : (K ∩ U).Nonempty := ⟨u, mem_inter.mpr ⟨huK, mem_filter.mpr ⟨mem_univ u, hfu⟩⟩⟩
        have hKsub : ¬ K ⊆ U := fun hsub => hrU (hsub hr)
        have h6U : 6 ≤ (border g U).card := h6 U hKU hKsub
        have hcongr : inside g K ∩ border g U =
            inside g K ∩ border g (K.filter fun v => (f v, h v) = (i, j)) := by
          refine inside_inter_border_congr fun v hv => ?_
          simp only [U, mem_filter, mem_univ, true_and, hv, Prod.mk.injEq]
          constructor
          · intro hfv
            have hhv : h v ∈ ({j} : Finset V) :=
              hj ▸ mem_image_of_mem h (mem_filter.mpr ⟨hv, hfv⟩)
            exact ⟨hfv, mem_singleton.mp hhv⟩
          · exact And.left
        rw [hj, card_singleton, sum_singleton, ← hcongr]
        omega

#print axioms mixed_cell

/-!
# Fiber sum of pairs

Divide the pair image of `K` into fibers by `f`.
Each fiber has the same sum as the `h`-image of the `f`-fiber in `K`.
-/

/-- Show that the fiber sum by `f` and `h` is equal to the sum on pairs `(f v, h v)`. -/
theorem mixed_fibers (K : Finset V) (f h : V → V) (w : V × V → ℕ) :
    (∑ i ∈ univ.image f, ∑ j ∈ (K.filter fun v => f v = i).image h, w (i,j)) =
      ∑ k ∈ K.image (fun v => (f v, h v)), w k := by
  have hmaps : ∀ k ∈ K.image (fun v => (f v, h v)), k.1 ∈ univ.image f := by
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨v, mem_univ v, rfl⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun i _ => ?_
  refine sum_bij (fun j _ => (i, j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    obtain ⟨hvK, hfv⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_image.mpr ⟨v, hvK, Prod.ext hfv rfl⟩, rfl⟩
  · intro _ _ _ _ heq
    exact (Prod.mk.inj heq).2
  · intro k hk
    obtain ⟨hkI, hki⟩ := mem_filter.mp hk
    obtain ⟨v, hvK, rfl⟩ := mem_image.mp hkI
    exact ⟨h v, mem_image.mpr ⟨v, mem_filter.mpr ⟨hvK, hki⟩, rfl⟩, Prod.ext hki.symm rfl⟩

#print axioms mixed_fibers

/-- Count the labels on all vertices and the additional labels on the core. -/
theorem mixed_labels (K : Finset V) (hne : K.Nonempty)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (h6 : ∀ U : Finset V, (K ∩ U).Nonempty → ¬ K ⊆ U → 6 ≤ (border g U).card)
    (hL : ∀ U : Finset V, U.Nonempty → U ⊂ K → 4 ≤ (inside g K ∩ border g U).card)
    (P : Finset E) (f h : V → V)
    (hf : ∀ e ∉ P, f (g e).1 = f (g e).2)
    (hh : ∀ e ∈ inside g K, e ∉ P → h (g e).1 = h (g e).2) :
    2 * ((univ.image f).card - 1) + ((K.image h).card - 1) ≤ P.card := by
  obtain ⟨r, hr⟩ := hne
  let F := inside g K
  let t (v : V) := (f v, h v)
  let T (i : V) := (K.filter fun v => f v = i).image h
  let b (p : V × V) := (F ∩ border g (K.filter fun v => t v = p)).card
  have hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K := fun _ he => mem_inside.mp he
  have hc := sum_le_sum (s := univ.image f) (mixed_cell K r hr h4 h6 hL f h)
  change (∑ i ∈ univ.image f, (4 + 2 * (T i).card)) ≤
    ∑ i ∈ univ.image f, (((Fᶜ ∩ border g (univ.filter fun v => f v = i)).card +
      ∑ j ∈ T i, b (i, j)) + if i = f r then 6 else 0) at hc
  have ht : (∑ i ∈ univ.image f, (T i).card) = (K.image t).card := by
    simpa [T, t] using mixed_fibers K f h (fun _ => 1)
  have he : (∑ i ∈ univ.image f, ∑ j ∈ T i, b (i,j)) =
      2 * (F.filter fun e => t (g e).1 ≠ t (g e).2).card :=
    (mixed_fibers K f h b).trans (class_edges K F hs t)
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ht,
      sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos (mem_image_of_mem f (mem_univ r)),
      he, class_edges univ Fᶜ (fun _ _ => ⟨mem_univ _, mem_univ _⟩) f] at hc
  have ha := card_le_card (show (F.filter fun e => t (g e).1 ≠ t (g e).2) ⊆ P ∩ F from by
    intro e he
    obtain ⟨hF, hne⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨Classical.byContradiction fun hn =>
      hne (Prod.ext (hf e hn) (hh e hF hn)), hF⟩)
  have hb := card_le_card (show (Fᶜ.filter fun e => f (g e).1 ≠ f (g e).2) ⊆ P ∩ Fᶜ from by
    intro e he
    obtain ⟨hF, hne⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨Classical.byContradiction fun hn => hne (hf e hn), hF⟩)
  have hd : (K.image h).card ≤ (K.image t).card := by
    simpa [image_image, t, Function.comp_def] using
      (card_image_le (s := K.image t) (f := Prod.snd))
  have hk : 0 < (K.image h).card := card_pos.mpr ⟨_, mem_image_of_mem h hr⟩
  have hu : 0 < (univ.image f).card := card_pos.mpr ⟨_, mem_image_of_mem f (mem_univ r)⟩
  have hp := card_inter_add_card_sdiff P F
  rw [sdiff_eq_inter_compl] at hp
  omega

#print axioms mixed_labels

omit [Fintype V] in
theorem packed_joins (K : Finset V) (F T : Finset E) (r : V)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (hc : let b := fun v => if v ∈ K then r else v
          let d := fun e => if e ∈ F then g e else (b (g e).1, b (g e).2)
          Connected d (Fᶜ ∪ T)) :
    Joins g (F ∩ T) K := by
  intro u hu v hv f hf
  let k (x : V) := if x ∈ K then f x else f r
  have h := hc k (by
    intro e he
    by_cases hF : e ∈ F
    · have hT := (mem_union.mp he).resolve_left (fun h => mem_compl.mp h hF)
      have hmem : e ∈ inside g K := mem_inside.mpr (hs e hF)
      simpa [hF, k, (hs e hF).1, (hs e hF).2] using
        hf e (mem_inter.mpr ⟨mem_inter.mpr ⟨hF, hT⟩, hmem⟩)
    · by_cases h1 : (g e).1 ∈ K <;> by_cases h2 : (g e).2 ∈ K <;> simp [k, hF, h1, h2]) u v
  simpa [k, hu, hv] using h

#print axioms packed_joins

/-- Two disjoint edge sets connect all vertices. A third disjoint set connects the core. -/
theorem two_and_core (K : Finset V) (hne : K.Nonempty)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (h6 : ∀ U : Finset V, (K ∩ U).Nonempty → ¬ K ⊆ U → 6 ≤ (border g U).card)
    (hL : ∀ U : Finset V, U.Nonempty → U ⊂ K → 4 ≤ (inside g K ∩ border g U).card) :
    ∃ R B T : Finset E, Connected g R ∧ Connected g B ∧ T ⊆ inside g K ∧
       Joins g T K ∧ Disjoint R B ∧ Disjoint (R ∪ B) T := by
  obtain ⟨r, hr⟩ := hne
  haveI : Nonempty V := ⟨r⟩
  let F := inside g K
  let b := fun v => if v ∈ K then r else v
  let d := fun e => if e ∈ F then g e else (b (g e).1, b (g e).2)
  let D : Fin 3 → E → V × V := ![g, g, d]
  let S : Fin 3 → Finset E := ![∅, ∅, Fᶜ]
  have hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K := fun _ he => mem_inside.mp he
  have hg : Connected g univ := by
    intro f hf u v
    refine core_constant univ univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
      (fun U hn hu => ?_) f hf u (mem_univ u) v (mem_univ v)
    rw [univ_inter]
    exact lt_of_lt_of_le (by decide : 0 < 4) (h4 U hn hu.ne)
  have ht : Connected d (Fᶜ ∪ F) :=
    core_attachments K F univ r hr (connected_mono hg subset_union_left)
      (core_constant K F hs (fun U hn hu => lt_of_lt_of_le (by decide : 0 < 4) (hL U hn hu)))
  have hd : Connected d univ := connected_mono ht (subset_univ _)
  have hall : ∀ i, Connected (D i) univ := by
    intro i
    fin_cases i
    · exact hg
    · exact hg
    · exact hd
  have rank (P : Finset E) :
      (∑ i, repairRank (D i) (S i) P) ≤ ∑ _e ∈ P, (1 : ℕ) := by
    obtain ⟨f, hf, ef⟩ := repair_rank_labels hg ∅ P
    obtain ⟨h, hh, eh⟩ := repair_rank_labels hd Fᶜ P
    have himg : univ.image h = K.image h :=
      forced_range (g := d) K ⟨r, hr⟩ F Fᶜ (fun e he => by simpa [d, he] using hs e he)
        ht h fun e he => hh e (Or.inl he)
    have hbound := mixed_labels K ⟨r, hr⟩ h4 h6 hL P f h (fun e he => hf e (Or.inr he))
      (fun e he hp => by simpa only [d, F, if_pos he] using hh e (Or.inr hp))
    rw [Fin.sum_univ_three, sum_const, smul_eq_mul, mul_one]
    change repairRank g ∅ P + repairRank g ∅ P + repairRank d Fᶜ P ≤ P.card
    rw [← ef, ← eh, himg, ← two_mul]
    exact hbound
  obtain ⟨W, hw, hu⟩ := repair_pack (S := S) (b := fun _ => 1) hall rank
  have h0 : Connected g (∅ ∪ W 0) := hw 0
  have h1 : Connected g (∅ ∪ W 1) := hw 1
  have h2 : Connected d (Fᶜ ∪ W 2) := hw 2
  rw [empty_union] at h0 h1
  refine ⟨W 0, W 1, F ∩ W 2, h0, h1, inter_subset_left, packed_joins K F (W 2) r hs h2,
    disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · intro e he he'
    have hl := hu e
    rw [Fin.sum_univ_three] at hl
    simp [he, he'] at hl
    omega
  · intro e he he'
    have hl := hu e
    rw [Fin.sum_univ_three] at hl
    have hz := (mem_inter.mp he').2
    rcases mem_union.mp he with h | h <;> simp [h, hz] at hl

#print axioms two_and_core


end
end RailBridge.Uniform
