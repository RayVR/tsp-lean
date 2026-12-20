import CoreWalk

/-!
# Label values on a connected set

Two label functions `a` and `b` connect a finite set `Z`.
The sum of `(Z.image a).card` and `(Z.image b).card` is equal to or less than `Z.card + 1`.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private lemma card_image_insert_eq {J : Type} [DecidableEq J] {W : Finset J} {f : J → V}
    {x y : J} (hx : x ∈ W) (hxy : f x = f y) :
    ((insert y W).image f).card = (W.image f).card := by
  rw [image_insert, insert_eq_of_mem (hxy ▸ mem_image_of_mem f hx)]

omit [Fintype V] in
/-- Show that `(Z.image a).card + (Z.image b).card` is equal to or less than `Z.card + 1`. -/
theorem linked_count {J : Type} [DecidableEq J] (Z : Finset J) (a b : J → V)
    (hc : ∀ W : Finset J, W.Nonempty → W ⊂ Z →
      ∃ x ∈ W, ∃ y ∈ Z, y ∉ W ∧ (a x = a y ∨ b x = b y)) :
    (Z.image a).card + (Z.image b).card ≤ Z.card + 1 := by
  by_cases hZ : Z.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hZ
    let S : Finset (Finset J) :=
      Z.powerset.filter fun W =>
        W.Nonempty ∧ (W.image a).card + (W.image b).card ≤ W.card + 1
    have hS : S.Nonempty := by
      refine ⟨{z₀}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hz₀),
        singleton_nonempty z₀, ?_⟩⟩
      simp
    obtain ⟨W, hWS, hmax⟩ := exists_max_image S card hS
    obtain ⟨hWZ, hWne, hWbd⟩ := mem_filter.mp hWS
    rw [mem_powerset] at hWZ
    by_cases hEq : W = Z
    · exact hEq ▸ hWbd
    · obtain ⟨x, hxW, y, hyZ, hyW, hxy⟩ := hc W hWne (hWZ.ssubset_of_ne hEq)
      have hcard : (insert y W).card = W.card + 1 := card_insert_of_not_mem hyW
      have hstep : ((insert y W).image a).card + ((insert y W).image b).card ≤
          (insert y W).card + 1 := by
        have himg (f : J → V) : ((insert y W).image f).card ≤ (W.image f).card + 1 := by
          rw [image_insert]
          exact card_insert_le (f y) (W.image f)
        rcases hxy with ha | hb
        · rw [card_image_insert_eq hxW ha, hcard]
          have := himg b
          omega
        · rw [card_image_insert_eq hxW hb, hcard]
          have := himg a
          omega
      have hins : insert y W ∈ S :=
        mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hyZ hWZ), insert_nonempty y W, hstep⟩
      have hle : (insert y W).card ≤ W.card := hmax (insert y W) hins
      omega
  · rw [not_nonempty_iff_eq_empty.mp hZ]
    simp

#print axioms linked_count


/-!
# Label values on a finite set with weights

Two label functions `a` and `b` and a weight function `w` give values on a finite set `Z`.
Each nonempty subset `W ⊂ Z` with no same `a` or `b` value in `Z \ W` has `2 ≤ ∑ z ∈ W, w z`.
Then `2 * ((Z.image a).card + (Z.image b).card)` is equal to or less than
`2 * Z.card + max 2 (∑ z ∈ Z, w z)`.
-/

omit [Fintype V] in
private lemma linked_cost_closed {J : Type} [DecidableEq J] {Z : Finset J} {a b : J → V}
    {w : J → ℕ}
    (hc : ∀ W : Finset J, W.Nonempty → W ⊂ Z →
      (∀ x ∈ W, ∀ y ∈ Z, a x = a y ∨ b x = b y → y ∈ W) →
      2 ≤ ∑ z ∈ W, w z) :
    ∀ n : ℕ, ∀ X : Finset J, X.card = n → X.Nonempty → X ⊆ Z →
      (∀ x ∈ X, ∀ y ∈ Z, a x = a y ∨ b x = b y → y ∈ X) →
      2 * ((X.image a).card + (X.image b).card) ≤
        2 * X.card + (∑ z ∈ X, w z) + (if X = Z then 2 - (∑ z ∈ X, w z) else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hcard hXne hXZ hXcl
    by_cases hconn : ∀ W : Finset J, W.Nonempty → W ⊂ X →
        ∃ x ∈ W, ∃ y ∈ X, y ∉ W ∧ (a x = a y ∨ b x = b y)
    · have hcnt := linked_count X a b hconn
      by_cases hEq : X = Z
      · rw [if_pos hEq]
        omega
      · have hwt : 2 ≤ ∑ z ∈ X, w z := hc X hXne (hXZ.ssubset_of_ne hEq) hXcl
        rw [if_neg hEq]
        omega
    · push_neg at hconn
      obtain ⟨W, hWne, hWX, hsep⟩ := hconn
      let Y : Finset J := X \ W
      have hWX_sub : W ⊆ X := hWX.subset
      have hWZ : W ⊆ Z := hWX_sub.trans hXZ
      have hYZ : Y ⊆ Z := sdiff_subset.trans hXZ
      have hdisj : Disjoint W Y := disjoint_sdiff
      have hunion : W ∪ Y = X := union_sdiff_of_subset hWX_sub
      have hYne : Y.Nonempty := by
        obtain ⟨y, hyX, hyW⟩ := exists_of_ssubset hWX
        exact ⟨y, mem_sdiff.mpr ⟨hyX, hyW⟩⟩
      have hcard_union : X.card = W.card + Y.card := by
        rw [← hunion, card_union_of_disjoint hdisj]
      have hWlt : W.card < n := by
        rw [← hcard]
        exact card_lt_card hWX
      have hYlt : Y.card < n := by
        have hWpos : 0 < W.card := hWne.card_pos
        omega
      have hWcl : ∀ x ∈ W, ∀ y ∈ Z, a x = a y ∨ b x = b y → y ∈ W := by
        intro x hxW y hyZ hxy
        have hyX : y ∈ X := hXcl x (hWX_sub hxW) y hyZ hxy
        by_contra hyW
        have hne := hsep x hxW y hyX hyW
        rcases hxy with ha | hb
        · exact hne.1 ha
        · exact hne.2 hb
      have hYcl : ∀ x ∈ Y, ∀ y ∈ Z, a x = a y ∨ b x = b y → y ∈ Y := by
        intro x hxY y hyZ hxy
        obtain ⟨hxX, hxW⟩ := mem_sdiff.mp hxY
        have hyX : y ∈ X := hXcl x hxX y hyZ hxy
        refine mem_sdiff.mpr ⟨hyX, fun hyW => ?_⟩
        have hne := hsep y hyW x hxX hxW
        rcases hxy with ha | hb
        · exact hne.1 ha.symm
        · exact hne.2 hb.symm
      have hWneZ : W ≠ Z := by
        rintro rfl
        have := card_le_card hXZ
        omega
      have hYneZ : Y ≠ Z := by
        rintro rfl
        have := card_le_card hXZ
        omega
      have hWbd := ih W.card hWlt W rfl hWne hWZ hWcl
      have hYbd := ih Y.card hYlt Y rfl hYne hYZ hYcl
      rw [if_neg hWneZ] at hWbd
      rw [if_neg hYneZ] at hYbd
      have himg (f : J → V) : (X.image f).card ≤ (W.image f).card + (Y.image f).card := by
        rw [← hunion, image_union]
        exact card_union_le (W.image f) (Y.image f)
      have hsum : ∑ z ∈ X, w z = (∑ z ∈ W, w z) + (∑ z ∈ Y, w z) := by
        rw [← hunion, sum_union hdisj]
      have ha := himg a
      have hb := himg b
      split_ifs <;> omega

omit [Fintype V] in
/-- Show that `2 * ((Z.image a).card + (Z.image b).card)` is equal to or less than
`2 * Z.card + max 2 (∑ z ∈ Z, w z)`. -/
theorem linked_cost {J : Type} [DecidableEq J] (Z : Finset J) (a b : J → V) (w : J → ℕ)
    (hc : ∀ W : Finset J, W.Nonempty → W ⊂ Z →
      (∀ x ∈ W, ∀ y ∈ Z, a x = a y ∨ b x = b y → y ∈ W) →
      2 ≤ ∑ z ∈ W, w z) :
    2 * ((Z.image a).card + (Z.image b).card) ≤ 2 * Z.card + max 2 (∑ z ∈ Z, w z) := by
  by_cases hZ : Z.Nonempty
  · have h := linked_cost_closed hc Z.card Z rfl hZ Subset.rfl fun _ _ _ hy _ => hy
    rw [if_pos rfl] at h
    omega
  · rw [not_nonempty_iff_eq_empty.mp hZ]
    simp

#print axioms linked_cost


/-!
# Edge sum for a label subset

Each edge in `F` has its two endpoints in `K`.
An edge with one end label in `W` adds one to the sum.
An edge with two different end labels in `W` adds two to the sum.
-/

omit [Fintype V] in
/-- Count the cut edges on `W` as the cut edges of `U` and two times a natural number. -/
theorem image_close {J : Type} [DecidableEq J] (K : Finset V) (F : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (t : V → J) (W : Finset J) :
    let U := K.filter fun v => t v ∈ W
    ∃ d : ℕ, (∑ z ∈ W, (F ∩ border g (K.filter fun v => t v = z)).card) =
      (F ∩ border g U).card + 2 * d := by
  intro U
  refine ⟨(F.filter fun e => t (g e).1 ∈ W ∧ t (g e).2 ∈ W ∧ t (g e).1 ≠ t (g e).2).card, ?_⟩
  simp_rw [← filter_mem_eq_inter, card_filter]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2⟩ := hs e he
  simp only [U, mem_border, mem_filter, h1, h2, true_and]
  by_cases h12 : t (g e).1 = t (g e).2
  · simp [h12]
  · have hsum : (∑ z ∈ W, if ¬ (t (g e).1 = z ↔ t (g e).2 = z) then 1 else 0) =
        (∑ z ∈ W, if t (g e).1 = z then 1 else 0) +
          (∑ z ∈ W, if t (g e).2 = z then 1 else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      by_cases h1z : t (g e).1 = z <;> by_cases h2z : t (g e).2 = z
      · exact absurd (h1z.trans h2z.symm) h12
      · simp [h1z, h2z]
      · simp [h1z, h2z]
      · simp [h1z, h2z]
    rw [hsum, sum_ite_eq, sum_ite_eq]
    by_cases hw1 : t (g e).1 ∈ W <;> by_cases hw2 : t (g e).2 ∈ W <;> simp [hw1, hw2, h12]

#print axioms image_close


/-!
# Payment sum for a closed label set

The nonempty set `W` is a subset of `K.image t` and is not equal to `K.image t`.
Each label in `K.image t` that has the same `f 0` or `f 1` as a label in `W` is in `W`.
The vertex set `U` for `W` has an even cut in `F` and an edge of `A` in `border g U`.
Thus, the payment sum on `W` is even and is a minimum of one.
As a result, the payment sum is a minimum of two.
-/

omit [Fintype V] [DecidableEq V] in
private lemma preimage_nonempty_ssubset {J : Type} [DecidableEq J]
    (K : Finset V) (t : V → J) (W : Finset J)
    (hWne : W.Nonempty) (hWss : W ⊂ K.image t) :
    (K.filter fun v => t v ∈ W).Nonempty ∧ (K.filter fun v => t v ∈ W) ⊂ K := by
  refine ⟨?_, Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun heq => ?_⟩⟩
  · obtain ⟨z, hzW⟩ := hWne
    obtain ⟨v, hvK, rfl⟩ := mem_image.mp (hWss.subset hzW)
    exact ⟨v, mem_filter.mpr ⟨hvK, hzW⟩⟩
  · obtain ⟨z, hzIm, hzW⟩ := exists_of_ssubset hWss
    obtain ⟨v, hvK, rfl⟩ := mem_image.mp hzIm
    rw [← heq] at hvK
    exact hzW (mem_filter.mp hvK).2

omit [Fintype V] [DecidableEq V] in
private lemma cell_nonempty_ssubset {J : Type} [DecidableEq J]
    (K : Finset V) (t : V → J) (W : Finset J)
    (hWss : W ⊂ K.image t) (hUss : (K.filter fun v => t v ∈ W) ⊂ K)
    {z : J} (hz : z ∈ W) :
    (K.filter fun v => t v = z).Nonempty ∧ (K.filter fun v => t v = z) ⊂ K := by
  refine ⟨?_, Finset.ssubset_of_subset_of_ssubset (fun v hv => ?_) hUss⟩
  · obtain ⟨v, hvK, rfl⟩ := mem_image.mp (hWss.subset hz)
    exact ⟨v, mem_filter.mpr ⟨hvK, rfl⟩⟩
  · obtain ⟨hvK, rfl⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hvK, hz⟩

omit [Fintype V] [DecidableEq E] in
private lemma border_cell_of_preimage {J : Type} [DecidableEq J]
    (K : Finset V) (F A : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K) (hA : A ⊆ F)
    (t : V → J) (W : Finset J)
    (hcross : ¬ Disjoint A (border g (K.filter fun v => t v ∈ W))) :
    ∃ z ∈ W, ¬ Disjoint A (border g (K.filter fun v => t v = z)) := by
  obtain ⟨e, heA, heb⟩ := Finset.not_disjoint_iff.mp hcross
  obtain ⟨h1, h2⟩ := hs e (hA heA)
  simp only [mem_border, mem_filter, h1, h2, true_and] at heb
  by_cases hw1 : t (g e).1 ∈ W
  · have hw2 : t (g e).2 ∉ W := fun h => heb (iff_of_true hw1 h)
    refine ⟨t (g e).1, hw1, Finset.not_disjoint_iff.mpr ⟨e, heA, ?_⟩⟩
    simp only [mem_border, mem_filter, h1, h2, true_and]
    exact fun h => hw2 (by rw [h.mp trivial]; exact hw1)
  · have hw2 : t (g e).2 ∈ W := by_contra fun h => heb (iff_of_false hw1 h)
    refine ⟨t (g e).2, hw2, Finset.not_disjoint_iff.mpr ⟨e, heA, ?_⟩⟩
    simp only [mem_border, mem_filter, h1, h2, true_and]
    exact fun h => hw1 (by rw [h.mpr trivial]; exact hw2)

omit [Fintype V] in
/-- Show that the payment sum on a closed label set is a minimum of two. -/
theorem closed_payment (K : Finset V) (F A : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K) (hA : A ⊆ F)
    (f : Fin 3 → V → V)
    (a : V → ℕ)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      ((F ∩ border g U).card = 4 ∧ Disjoint A (border g U)) ∨
      5 ≤ (F ∩ border g U).card + 2 * ∑ v ∈ U, a v)
    (hsat : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      (∀ x ∈ U, ∀ y ∈ K, f 0 x = f 0 y → y ∈ U) →
      (∀ x ∈ U, ∀ y ∈ K, f 1 x = f 1 y → y ∈ U) →
      Even (F ∩ border g U).card ∧ ¬ Disjoint A (border g U)) :
    let t := fun v (i : Fin 3) => f i v
    let cell := fun z => K.filter fun v => t v = z
    let w := fun z => (F ∩ border g (cell z)).card + 2 * ∑ v ∈ cell z, a v - 4
    ∀ W : Finset (Fin 3 → V), W.Nonempty → W ⊂ K.image t →
      (∀ x ∈ W, ∀ y ∈ K.image t, x 0 = y 0 ∨ x 1 = y 1 → y ∈ W) →
      2 ≤ ∑ z ∈ W, w z := by
  intro t cell w W hWne hWss hWcl
  let U := K.filter fun v => t v ∈ W
  obtain ⟨hUne, hUss⟩ := preimage_nonempty_ssubset K t W hWne hWss
  have hU0 : ∀ x ∈ U, ∀ y ∈ K, f 0 x = f 0 y → y ∈ U := fun x hx y hy h0 =>
    mem_filter.mpr ⟨hy, hWcl (t x) (mem_filter.mp hx).2 (t y) (mem_image_of_mem t hy) (Or.inl h0)⟩
  have hU1 : ∀ x ∈ U, ∀ y ∈ K, f 1 x = f 1 y → y ∈ U := fun x hx y hy h1 =>
    mem_filter.mpr ⟨hy, hWcl (t x) (mem_filter.mp hx).2 (t y) (mem_image_of_mem t hy) (Or.inr h1)⟩
  obtain ⟨⟨k, hk⟩, hUcross⟩ := hsat U hUne hUss hU0 hU1
  have hcell : ∀ z ∈ W, (cell z).Nonempty ∧ cell z ⊂ K := fun z hz =>
    cell_nonempty_ssubset K t W hWss hUss hz
  have hadd : ∀ z ∈ W, w z + 4 = (F ∩ border g (cell z)).card + 2 * ∑ v ∈ cell z, a v := by
    intro z hz
    have h4 : 4 ≤ (F ∩ border g (cell z)).card + 2 * ∑ v ∈ cell z, a v := by
      rcases hcut (cell z) (hcell z hz).1 (hcell z hz).2 with ⟨hcard, _⟩ | h5 <;> omega
    dsimp only [w]
    omega
  have hsum : (∑ z ∈ W, w z) + W.card * 4 =
      (∑ z ∈ W, (F ∩ border g (cell z)).card) + 2 * ∑ z ∈ W, ∑ v ∈ cell z, a v := by
    calc
      (∑ z ∈ W, w z) + W.card * 4
        = ∑ z ∈ W, (w z + 4) := by rw [sum_add_distrib, sum_const, smul_eq_mul]
      _ = ∑ z ∈ W, ((F ∩ border g (cell z)).card + 2 * ∑ v ∈ cell z, a v) :=
          sum_congr rfl hadd
      _ = (∑ z ∈ W, (F ∩ border g (cell z)).card) + 2 * ∑ z ∈ W, ∑ v ∈ cell z, a v := by
          rw [sum_add_distrib, ← mul_sum]
  obtain ⟨d, himg⟩ := image_close K F hs t W
  obtain ⟨z0, hz0, hcross0⟩ := border_cell_of_preimage K F A hs hA t W hUcross
  have hpos : 1 ≤ w z0 := by
    rcases hcut (cell z0) (hcell z0 hz0).1 (hcell z0 hz0).2 with ⟨_, hdisj⟩ | h5
    · exact (hcross0 hdisj).elim
    · dsimp only [w]; omega
  have hge1 : 1 ≤ ∑ z ∈ W, w z := hpos.trans (single_le_sum (fun _ _ => Nat.zero_le _) hz0)
  change (∑ z ∈ W, (F ∩ border g (cell z)).card) = (F ∩ border g U).card + 2 * d at himg
  omega

#print axioms closed_payment


/-!
# A rank estimate for two colors and a parity correction

A class needs four free edges if its cut has no edge of the first walk in the core.
A different class needs five. Each of three marks gives two units.
-/

private theorem weight_count {J : Type} [DecidableEq J] (Z : Finset J) (d a : J → ℕ)
    (ha : ∑ z ∈ Z, a z ≤ 3)
    (hd : ∀ z ∈ Z, d z = 4 ∨ 5 ≤ d z + 2 * a z) (e : ℕ)
    (he : ∑ z ∈ Z, d z = 2 * e) :
    4 * Z.card + max 2 (∑ z ∈ Z, (d z + 2 * a z - 4)) ≤ 2 * e + 6 := by
  let w := fun z => d z + 2 * a z - 4
  have heq : (∑ z ∈ Z, w z) + 4 * Z.card = 2 * e + 2 * ∑ z ∈ Z, a z := by
    rw [← he, mul_comm 4, ← smul_eq_mul,
      ← sum_const, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun z hz => Nat.sub_add_cancel (by have := hd z hz; omega)
  change 4 * Z.card + max 2 (∑ z ∈ Z, w z) ≤ _
  by_cases hw : ∑ z ∈ Z, w z = 0
  · have hzero : ∑ z ∈ Z, a z = 0 := by
      refine sum_eq_zero fun z hz => ?_
      have hz' := sum_eq_zero_iff.mp hw z hz
      unfold w at hz'
      have := hd z hz
      omega
    omega
  · omega

omit [Fintype V] in
theorem covered_classes (K : Finset V) (hne : K.Nonempty) (F A : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K) (hA : A ⊆ F)
    (f : Fin 3 → V → V)
    (a : V → ℕ) (ha : ∑ v ∈ K, a v ≤ 3)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      ((F ∩ border g U).card = 4 ∧ Disjoint A (border g U)) ∨
      5 ≤ (F ∩ border g U).card + 2 * ∑ v ∈ U, a v)
    (hsat : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      (∀ x ∈ U, ∀ y ∈ K, f 0 x = f 0 y → y ∈ U) →
      (∀ x ∈ U, ∀ y ∈ K, f 1 x = f 1 y → y ∈ U) →
      Even (F ∩ border g U).card ∧ ¬ Disjoint A (border g U)) :
    (∑ i, ((K.image (f i)).card - 1)) ≤
        (F.filter fun e => (fun i => f i (g e).1) ≠ fun i => f i (g e).2).card := by
  let t := fun v (i : Fin 3) => f i v
  let Z := K.image t
  let cell := fun z => K.filter fun v => t v = z
  let w := fun z => (F ∩ border g (cell z)).card + 2 * ∑ v ∈ cell z, a v - 4
  have hmap (i : Fin 3) : Z.image (fun z => z i) = K.image (f i) := by
    simp only [Z, image_image, t, Function.comp_def]
  have hi (i : Fin 3) : (K.image (f i)).card ≤ Z.card := by
    rw [← hmap]
    exact card_image_le
  by_cases hZ : Z.card ≤ 1
  · have hz (i : Fin 3) : (K.image (f i)).card - 1 = 0 := Nat.sub_eq_zero_of_le ((hi i).trans hZ)
    simp [hz]
  have hc (z : Fin 3 → V) (hz : z ∈ Z) : (cell z).Nonempty ∧ cell z ⊂ K := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, hne'⟩ := exists_ne_of_one_lt_card (lt_of_not_ge hZ) (t v)
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    exact ⟨⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩, filter_subset _ K,
      fun h => hne' (mem_filter.mp (h hu)).2⟩
  have hbound := linked_cost Z (fun z => z 0) (fun z => z 1) w
    (closed_payment K F A hs hA f a hcut hsat)
  rw [hmap 0, hmap 1] at hbound
  let d := fun z => (F ∩ border g (cell z)).card
  let charge := fun z => ∑ v ∈ cell z, a v
  have hcharge : ∑ z ∈ Z, charge z ≤ 3 := by
    unfold Z charge cell
    rw [sum_fiberwise_of_maps_to (g := t) (fun v hv => mem_image_of_mem t hv)]
    exact ha
  have hd (z) (hz : z ∈ Z) : d z = 4 ∨ 5 ≤ d z + 2 * charge z :=
    (hcut _ (hc z hz).1 (hc z hz).2).imp_left And.left
  have hcst : 4 * Z.card + max 2 (∑ z ∈ Z, w z) ≤
      2 * (F.filter fun e => t (g e).1 ≠ t (g e).2).card + 6 :=
    weight_count Z d charge hcharge hd _ (class_edges K F hs t)
  have hpos (i : Fin 3) := (hne.image (f i)).card_pos
  change (∑ i, ((K.image (f i)).card - 1)) ≤ (F.filter fun e => t (g e).1 ≠ t (g e).2).card
  rw [Fin.sum_univ_three]
  have hi2 := hi 2
  have hp0 := hpos 0
  have hp1 := hpos 1
  have hp2 := hpos 2
  omega

#print axioms covered_classes


end
end RailBridge.Uniform
