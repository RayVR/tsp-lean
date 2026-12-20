import ComponentDebt

/-!
# Long even components

Each vertex of a component with two or more vertices has even degree of two or more in `X`.
Each active edge of the component has two endpoints in the component.
The degree sum shows that the component has a minimum of 21 vertices.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

theorem long_even_component (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : ∀ S : Finset V, 2 ≤ S.card → S.card < 21 → (inside g S).card < S.card)
    (hX : EvenState g X)
    {A : Finset V} (hA : A ∈ (clusters g X univ).parts)
    (hn : 2 ≤ A.card) : 21 ≤ A.card := by
  let g' : ↥X → V × V := fun e => g e.val
  have hX' : EvenState g' univ := fun f => by
    change (∑ e : ↥X, (f (g e.val).1 + f (g e.val).2)) = 0
    rw [sum_coe_sort X (fun e => f (g e).1 + f (g e).2)]
    exact hX f
  obtain ⟨_, _, hJ, hdisj⟩ := mem_clusters.mp hA
  rw [across_full] at hdisj
  have hdeg : ∀ v ∈ A, 2 ≤ (border g' {v}).card := by
    intro v hv
    obtain ⟨k, hk⟩ := even_border hX' {v}
    have hss : ({v} : Finset V) ⊂ A := Finset.ssubset_iff_subset_ne.mpr
      ⟨singleton_subset_iff.mpr hv, fun h => by rw [← h, card_singleton] at hn; omega⟩
    obtain ⟨e, heX, heA⟩ := not_disjoint_iff.mp
      (joins_iff_cut.mp hJ {v} (singleton_nonempty v) hss)
    have hpos : 0 < (border g' {v}).card := card_pos.mpr
      ⟨⟨e, heX⟩, mem_border.mpr (mem_across.mp heA).2.2⟩
    omega
  have hlow : 2 * A.card ≤ ∑ v ∈ A, (border g' {v}).card := by
    calc
      2 * A.card = ∑ _v ∈ A, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ A, (border g' {v}).card := sum_le_sum hdeg
  have hsum := border_sum (g := g') A (⊥ : Finpartition A)
  have hparts : ∑ B ∈ (⊥ : Finpartition A).parts, (border g' B).card =
      ∑ v ∈ A, (border g' {v}).card := by
    simp [Finpartition.parts_bot]
  have hbd : border g' A = ∅ := by
    ext e
    simp only [mem_border, not_mem_empty, iff_false]
    exact fun he => disjoint_left.mp hdisj e.2 (mem_border.mpr he)
  have hfilt : ((inside g' A).filter fun e =>
      (⊥ : Finpartition A).part (g' e).1 ≠ (⊥ : Finpartition A).part (g' e).2) =
      inside g' A := by
    refine filter_true_of_mem fun e he => ?_
    obtain ⟨h1, h2⟩ := mem_inside.mp he
    have hpart : ∀ v ∈ A, (⊥ : Finpartition A).part v = {v} := fun v hv =>
      (⊥ : Finpartition A).part_eq_of_mem (by simp [Finpartition.parts_bot, hv])
        (mem_singleton_self v)
    rw [hpart _ h1, hpart _ h2]
    exact singleton_injective.ne (hl e.val)
  have hins : (inside g' A).card ≤ (inside g A).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro e he
    simpa [g'] using he
  rw [hparts, hbd, card_empty, zero_add, hfilt] at hsum
  by_cases hlt : A.card < 21
  · have := hg A hn hlt
    omega
  · omega

#print axioms RailBridge.Uniform.long_even_component

/-!
# Cut volume of singleton and large parts

Each singleton part has a cut of four edges.
Each part of the partition is a singleton or has two or more vertices.
Thus the singleton cuts and the cuts of larger parts give the total cut sum.
-/

theorem cut_singleton_volume (D : Finset E)
    (h4 : ∀ v : V, (border g {v}).card = 4) :
    let C := (clusters g D univ).parts
    let R := univ.filter fun v => ({v} : Finset V) ∈ C
    4 * R.card + ∑ A ∈ C.filter (fun A => 2 ≤ A.card), (border g A).card ≤
      2 * (univ \ D).card := by
  dsimp only
  set P := clusters g D univ
  set C := P.parts
  set R := univ.filter fun v => ({v} : Finset V) ∈ C
  set L := C.filter fun A => A.card = 1
  have hsum : ∑ A ∈ C, (border g A).card ≤ 2 * (univ \ D).card := by
    simpa [C, P, show univ \ (univ \ D) = D by ext; simp] using border_sum_le (g := g) (univ \ D)
  have hR : R.card = L.card := by
    have himg : R.image (fun v => ({v} : Finset V)) = L := by
      ext A
      simp only [mem_image, mem_filter, mem_univ, true_and, R, L]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨hv, card_singleton v⟩
      · rintro ⟨hAC, hA1⟩
        obtain ⟨v, rfl⟩ := card_eq_one.mp hA1
        exact ⟨v, hAC, rfl⟩
    rw [← himg, card_image_of_injective _ singleton_injective]
  have hL : 4 * L.card = ∑ A ∈ L, (border g A).card := by
    calc
      4 * L.card = ∑ _ ∈ L, 4 := by simp [mul_comm]
      _ = ∑ A ∈ L, (border g A).card := sum_congr rfl fun A hA => by
        obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_filter.mp hA).2
        exact (h4 v).symm
  have hM : C.filter (fun A => 2 ≤ A.card) = C \ L := by
    ext A
    simp only [mem_filter, mem_sdiff, L]
    constructor
    · rintro ⟨hAC, h2⟩
      exact ⟨hAC, fun h => by omega⟩
    · rintro ⟨hAC, hnot⟩
      have hpos : 1 ≤ A.card := card_pos.mpr (P.nonempty_of_mem_parts hAC)
      have hne1 : A.card ≠ 1 := fun h1 => hnot ⟨hAC, h1⟩
      exact ⟨hAC, by omega⟩
  rw [hR, hL, hM, add_comm, sum_sdiff (filter_subset _ _)]
  exact hsum

#print axioms RailBridge.Uniform.cut_singleton_volume

/-!
# Debt limit from large free parts

Each component of `X ∪ D` with no large free part is a component of `X`.
By `long_even_component`, its debt is zero.
Each other component of `X ∪ D` has a maximum debt of 147.
The sum for all components gives the total limit.
-/

private lemma free_part_subset {A : Finset V}
    (hA : A ∈ (clusters g (X ∪ D) univ).parts) {v : V} (hv : v ∈ A) :
    (clusters g D univ).part v ⊆ A := by
  intro u hu
  have hr : (paths g (X ∪ D) univ).r v u := fun f hf =>
    (mem_part.mp hu).2.2 f fun e he =>
      hf e (mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp he).1, (mem_inter.mp he).2⟩)
  rw [← (clusters g (X ∪ D) univ).part_eq_of_mem hA hv]
  exact mem_part.mpr ⟨mem_univ v, mem_univ u, hr⟩

private lemma mem_clusters_of_lone (hl : ∀ e, (g e).1 ≠ (g e).2) {A : Finset V}
    (hA : A ∈ (clusters g (X ∪ D) univ).parts)
    (hlone : ∀ v ∈ A, ({v} : Finset V) ∈ (clusters g D univ).parts) :
    A ∈ (clusters g X univ).parts := by
  obtain ⟨hne, hsub, hJ, hdisj⟩ := mem_clusters.mp hA
  refine mem_clusters.mpr ⟨hne, hsub, ?_, hdisj.mono_left subset_union_left⟩
  intro v hv u hu f hf
  refine hJ v hv u hu f fun e he => ?_
  obtain ⟨heUD, heA⟩ := mem_inter.mp he
  rcases mem_union.mp heUD with heX | heD
  · exact hf e (mem_inter.mpr ⟨heX, heA⟩)
  · exfalso
    have hsing := hlone (g e).1 (mem_inside.mp heA).1
    have hr : (paths g D univ).r (g e).1 (g e).2 := fun h hh =>
      hh e (mem_inter.mpr ⟨heD, mem_inside.mpr ⟨mem_univ _, mem_univ _⟩⟩)
    have hmem : (g e).2 ∈ (clusters g D univ).part (g e).1 :=
      mem_part.mpr ⟨mem_univ _, mem_univ _, hr⟩
    rw [(clusters g D univ).part_eq_of_mem hsing (mem_singleton_self _), mem_singleton] at hmem
    exact hl e hmem.symm

private lemma partDebt_le (hX : EvenState g X)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : ∀ S : Finset V, 2 ≤ S.card → S.card < 21 → (inside g S).card < S.card)
    {A : Finset V} (hA : A ∈ (clusters g (X ∪ D) univ).parts) :
    partDebt g D 21 A ≤ 147 * ((largeFree g D).filter fun B => B ⊆ A).card := by
  unfold partDebt
  set L := (largeFree g D).filter fun B => B ⊆ A
  split_ifs with hn
  · by_cases hL : 0 < L.card
    · omega
    · have hlone : ∀ v ∈ A, ({v} : Finset V) ∈ (clusters g D univ).parts := by
        intro v hv
        let B := (clusters g D univ).part v
        have hB : B ∈ (clusters g D univ).parts := (clusters g D univ).part_mem.mpr (mem_univ v)
        have hvB : v ∈ B := (clusters g D univ).mem_part_self.mpr (mem_univ v)
        have hBA : B ⊆ A := free_part_subset hA hv
        have hlt : B.card < 2 := Nat.lt_of_not_ge fun hge =>
          hL (card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_filter.mpr ⟨hB, hge⟩, hBA⟩⟩)
        have hcard : B.card = 1 := by
          have := card_pos.mpr ⟨v, hvB⟩
          omega
        obtain ⟨w, hw⟩ := card_eq_one.mp hcard
        rw [hw] at hB hvB
        exact (mem_singleton.mp hvB) ▸ hB
      have hsub : A ⊆ loneFree g D := fun v hv => mem_filter.mpr ⟨mem_univ v, hlone v hv⟩
      have hinter : (A ∩ loneFree g D).card = A.card := by
        rw [inter_eq_left.mpr hsub]
      have hlong : 21 ≤ A.card :=
        long_even_component hl hg hX (mem_clusters_of_lone hl hA hlone) hn
      omega
  · exact Nat.zero_le _

theorem debt_large (hX : EvenState g X)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : ∀ S : Finset V, 2 ≤ S.card → S.card < 21 → (inside g S).card < S.card)
    (D : Finset E) :
    ∑ A ∈ (clusters g (X ∪ D) univ).parts, partDebt g D 21 A ≤
      147 * (largeFree g D).card := by
  let P := clusters g (X ∪ D) univ
  have hdisj : (P.parts : Set (Finset V)).PairwiseDisjoint
      fun A => (largeFree g D).filter fun B => B ⊆ A := by
    intro A₁ hA₁ A₂ hA₂ hne
    rw [Function.onFun, disjoint_left]
    intro B hB₁ hB₂
    have hcard : 2 ≤ B.card := (mem_filter.mp (mem_filter.mp hB₁).1).2
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < B.card)
    exact hne (P.eq_of_mem_parts hA₁ hA₂ ((mem_filter.mp hB₁).2 hv) ((mem_filter.mp hB₂).2 hv))
  calc
    ∑ A ∈ P.parts, partDebt g D 21 A
      ≤ ∑ A ∈ P.parts, 147 * ((largeFree g D).filter fun B => B ⊆ A).card :=
        sum_le_sum fun A hA => partDebt_le hX hl hg hA
    _ = 147 * ∑ A ∈ P.parts, ((largeFree g D).filter fun B => B ⊆ A).card :=
        (mul_sum _ _ _).symm
    _ = 147 * (P.parts.biUnion fun A => (largeFree g D).filter fun B => B ⊆ A).card := by
        rw [card_biUnion hdisj]
    _ ≤ 147 * (largeFree g D).card :=
        Nat.mul_le_mul_left 147 (card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _))

#print axioms RailBridge.Uniform.debt_large


end
end RailBridge.Uniform
