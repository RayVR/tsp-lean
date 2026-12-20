import CoreRank

/-!
# Core cut parity and forced loss

A cut of `K` with five free edges has a color that connects its two sides.
A map that is constant on this color must have a common value on the two sides.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private lemma even_card_inter_border {K U : Finset V} {F : Finset E}
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    {φ : V → ZMod 2}
    (hφ : ∀ v ∈ K, φ v = if v ∈ U then 1 else 0)
    (hsum : (∑ e ∈ F, (φ (g e).1 + φ (g e).2)) = 0) :
    Even (F ∩ border g U).card := by
  have hcast : ((F ∩ border g U).card : ZMod 2) = 0 := by
    have heq : ((F ∩ border g U).card : ZMod 2) = ∑ e ∈ F, (φ (g e).1 + φ (g e).2) := by
      rw [← filter_mem_eq_inter, card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨h1, h2⟩ := hs e he
      rw [hφ _ h1, hφ _ h2]
      by_cases hu1 : (g e).1 ∈ U <;> by_cases hu2 : (g e).2 ∈ U <;>
        simp [mem_border, hu1, hu2, zmod_two_double]
    exact heq.trans hsum
  exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp hcast)

omit [Fintype V] in
theorem saturated_even (K : Finset V) (F R B : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (hRF : Disjoint R F) (hBF : Disjoint B F) (hRB : Disjoint R B)
    (hE : R ∪ B ∪ F = univ) (he : EvenState g univ)
    (hpar : ∀ f : V → ZMod 2, (∀ v ∈ K, f v = 0) →
      (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 0)
    (f : Fin 3 → V → V)
    (h0 : ∀ e ∈ R, f 0 (g e).1 = f 0 (g e).2)
    (h1 : ∀ e ∈ B, f 1 (g e).1 = f 1 (g e).2)
    (U : Finset V)
    (hu0 : ∀ x ∈ U, ∀ y ∈ K, f 0 x = f 0 y → y ∈ U)
    (hu1 : ∀ x ∈ U, ∀ y ∈ K, f 1 x = f 1 y → y ∈ U) :
    Even (F ∩ border g U).card := by
    let φ : Fin 3 → V → ZMod 2 := fun i v => if f i v ∈ U.image (f i) then 1 else 0
    have hφK (i : Fin 3) (hu : ∀ x ∈ U, ∀ y ∈ K, f i x = f i y → y ∈ U) :
        ∀ v ∈ K, φ i v = if v ∈ U then 1 else 0 := by
      intro v hvK
      by_cases hvU : v ∈ U
      · simp only [φ, hvU, ↓reduceIte, mem_image]
        exact if_pos ⟨v, hvU, rfl⟩
      · simp only [φ, hvU, ↓reduceIte, mem_image]
        exact if_neg fun ⟨x, hxU, hfx⟩ => hvU (hu x hxU v hvK hfx)
    have hR0 : (∑ e ∈ R, (φ 0 (g e).1 + φ 0 (g e).2)) = 0 := by
      refine sum_eq_zero fun e heR => ?_
      have heq : φ 0 (g e).1 = φ 0 (g e).2 := by simp [φ, h0 e heR]
      rw [heq]
      exact zmod_two_double _
    have hB1 : (∑ e ∈ B, (φ 1 (g e).1 + φ 1 (g e).2)) = 0 := by
      refine sum_eq_zero fun e heB => ?_
      have heq : φ 1 (g e).1 = φ 1 (g e).2 := by simp [φ, h1 e heB]
      rw [heq]
      exact zmod_two_double _
    have hR01 : (∑ e ∈ R, ((φ 0 (g e).1 + φ 1 (g e).1) + (φ 0 (g e).2 + φ 1 (g e).2))) = 0 :=
      hpar (fun v => φ 0 v + φ 1 v) fun v hvK => by
        dsimp only
        rw [hφK 0 hu0 v hvK, hφK 1 hu1 v hvK]
        exact zmod_two_double _
    have hR1 : (∑ e ∈ R, (φ 1 (g e).1 + φ 1 (g e).2)) = 0 := by
      have hsplit : (∑ e ∈ R, ((φ 0 (g e).1 + φ 1 (g e).1) + (φ 0 (g e).2 + φ 1 (g e).2))) =
          (∑ e ∈ R, (φ 0 (g e).1 + φ 0 (g e).2)) + (∑ e ∈ R, (φ 1 (g e).1 + φ 1 (g e).2)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun e _ => by ring
      rw [hsplit, hR0, zero_add] at hR01
      exact hR01
    have hF1 : (∑ e ∈ F, (φ 1 (g e).1 + φ 1 (g e).2)) = 0 := by
      have hall := he (φ 1)
      rw [← hE, sum_union (disjoint_union_left.mpr ⟨hRF, hBF⟩), sum_union hRB,
        hR1, hB1, zero_add, zero_add] at hall
      exact hall
    exact even_card_inter_border hs (hφK 1 hu1) hF1

#print axioms saturated_even

omit [Fintype V] in
theorem forced_loss (K : Finset V) (F R B : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (hRF : Disjoint R F) (hBF : Disjoint B F) (hRB : Disjoint R B)
    (hE : R ∪ B ∪ F = univ) (he : EvenState g univ)
    (hpar : ∀ f : V → ZMod 2, (∀ v ∈ K, f v = 0) →
      (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 0)
    (h5 : ∀ U : Finset V, U.Nonempty → U ⊂ K → 5 ≤ (F ∩ border g U).card)
    (f : Fin 3 → V → V)
    (h0 : ∀ e ∈ R, f 0 (g e).1 = f 0 (g e).2)
    (h1 : ∀ e ∈ B, f 1 (g e).1 = f 1 (g e).2)
    (U : Finset V) (hn : U.Nonempty) (hu : U ⊂ K) :
    6 ≤ (F ∩ border g U).card + (∑ i : Fin 3, if ∃ x ∈ U, ∃ y ∈ K, y ∉ U ∧ f i x = f i y then 1 else 0) := by
  have h5U : 5 ≤ (F ∩ border g U).card := h5 U hn hu
  by_cases hsum : (∑ i : Fin 3, if ∃ x ∈ U, ∃ y ∈ K, y ∉ U ∧ f i x = f i y then 1 else 0) = 0
  · have hno : ∀ i : Fin 3, ¬ ∃ x ∈ U, ∃ y ∈ K, y ∉ U ∧ f i x = f i y := by
      intro i hi
      have hterm := (sum_eq_zero_iff.mp hsum) i (mem_univ i)
      simp [hi] at hterm
    obtain ⟨k, hk⟩ := saturated_even K F R B hs hRF hBF hRB hE he hpar f h0 h1 U
      (fun x hx y hy hxy => Classical.byContradiction fun hn => hno 0 ⟨x, hx, y, hy, hn, hxy⟩)
      (fun x hx y hy hxy => Classical.byContradiction fun hn => hno 1 ⟨x, hx, y, hy, hn, hxy⟩)
    omega
  · omega

#print axioms forced_loss


/-!
# Connected cores and active edge sets

Each nonempty proper subset of the core has an edge to its complement in the core.
A map that agrees on all edges of the core has the same value on all vertices of the core.
If the core is the full vertex set, the edge set is connected.
-/

omit [Fintype V] in
/-- Show that a map that agrees on all edges of a connected core is constant on the core. -/
theorem core_constant (K : Finset V) (F : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (hpos : ∀ U : Finset V, U.Nonempty → U ⊂ K → 0 < (F ∩ border g U).card)
    (f : V → Bool) (hf : ∀ e ∈ F, f (g e).1 = f (g e).2) :
    ∀ u ∈ K, ∀ v ∈ K, f u = f v := by
  have hJ : Joins g F K := joins_iff_cut.mpr fun A hAne hAK hdisj => by
    obtain ⟨e, he⟩ := card_pos.mp (hpos A hAne hAK)
    obtain ⟨heF, heB⟩ := mem_inter.mp he
    exact disjoint_left.mp hdisj heF (mem_inter.mpr ⟨mem_inside.mpr (hs e heF), heB⟩)
  exact fun u hu v hv => hJ u hu v hv f fun e he => hf e (mem_inter.mp he).1

/-- Show that an edge set with a minimum of 5 edges across each cut is connected. -/
theorem wide_active [Nontrivial V] (F : Finset E)
    (h5 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 5 ≤ (F ∩ border g U).card) :
    Connected g F := by
  intro f hf u v
  exact core_constant univ F (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (fun U hU hsub => lt_of_lt_of_le (by decide : 0 < 5) (h5 U hU hsub.ne)) f hf u (mem_univ u) v (mem_univ v)

#print axioms core_constant
#print axioms wide_active


/-!
# Connected edges after vertex contraction

For each edge not in `F`, the map `d` moves each endpoint in `K` to `r`.
If a map `f : V → Bool` is constant on all edges of `d`, then `hfree` makes `f` constant on `K`.
Thus `f` has the same value at `b v` and `v` for each vertex `v`.
Then `f` is constant on all edges of `g`, and `hR` makes `f` constant on all vertices.
-/

omit [Fintype V] in
/-- Show that `Fᶜ ∪ F` is connected for the edge map `d`. -/
theorem core_attachments (K : Finset V) (F R : Finset E) (r : V) (hr : r ∈ K)
    (hR : Connected g (R ∪ F))
    (hfree : ∀ f : V → Bool, (∀ e ∈ F, f (g e).1 = f (g e).2) →
      ∀ u ∈ K, ∀ v ∈ K, f u = f v) :
    let b := fun v => if v ∈ K then r else v
    let d := fun e => if e ∈ F then g e else (b (g e).1, b (g e).2)
    Connected d (Fᶜ ∪ F) := by
  intro b d f hf
  have hF : ∀ e ∈ F, f (g e).1 = f (g e).2 := fun e he => by
    have hde := hf e (mem_union_right _ he)
    simpa [d, he] using hde
  have hK := hfree f hF
  have hb : ∀ v, f (b v) = f v := fun v => by
    by_cases hv : v ∈ K
    · simpa [b, hv] using hK r hr v hv
    · simp [b, hv]
  refine hR f fun e _ => ?_
  by_cases he : e ∈ F
  · exact hF e he
  · have hde := hf e (mem_union_left _ (mem_compl.mpr he))
    simpa [d, he, hb] using hde

#print axioms core_attachments


/-!
# Core edge parity

Each edge in `F` has its two endpoints in `K`.
The parity of `R` is zero on each function that is zero on `K`.
For edges not in `F`, the graph `d` sends each endpoint in `K` to `r`.
If `T ⊆ F` and `d` is connected on `Fᶜ ∪ T`, a subset `W ⊆ T` has the same parity as `R` on all vertices.
-/

/-- Give a subset of `T` that has the same parity as `R` on all vertices. -/
theorem core_parity (K : Finset V) (F R T : Finset E) (r : V) (hr : r ∈ K)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (hpar : ∀ f : V → ZMod 2, (∀ v ∈ K, f v = 0) →
      (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 0)
    (hT : T ⊆ F)
    (hc :
      let b := fun v => if v ∈ K then r else v
      let d := fun e => if e ∈ F then g e else (b (g e).1, b (g e).2)
      Connected d (Fᶜ ∪ T)) :
    ∃ W ⊆ T, ∀ f : V → ZMod 2,
      (∑ e ∈ W, (f (g e).1 + f (g e).2)) = ∑ e ∈ R, (f (g e).1 + f (g e).2) := by
  let b : V → V := fun v => if v ∈ K then r else v
  let d : E → V × V := fun e => if e ∈ F then g e else (b (g e).1, b (g e).2)
  let L : (V → ZMod 2) → ZMod 2 := fun f => ∑ e ∈ R, (f (g e).1 + f (g e).2)
  have hL_add : ∀ f₁ f₂, L (f₁ + f₂) = L f₁ + L f₂ := fun f₁ f₂ => by
    simp only [L, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  have hL_const : L (fun _ => 1) = 0 := by simp [L, zmod_two_double]
  obtain ⟨S, hS⟩ := subset_parity_exists (fun e : ↥(Fᶜ ∪ T) => d e.val)
    (fun f hf => hc f fun e he => hf ⟨e, he⟩) L hL_add hL_const
  let S' : Finset E := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS'_sub : S' ⊆ Fᶜ ∪ T := fun _ he => by
    rcases mem_map.mp he with ⟨x, _, rfl⟩
    exact x.2
  refine ⟨S' ∩ T, inter_subset_right, fun f => ?_⟩
  let f' : V → ZMod 2 := fun v => if v ∈ K then f v else f r
  have hfb : ∀ x, f' (b x) = f r := fun x => by
    by_cases hx : x ∈ K
    · simp only [b, f', if_pos hx, if_pos hr]
    · simp only [b, f', if_neg hx]
  have hLf' : L f' = L f := by
    have hzero : L (f + f') = 0 := hpar (f + f') fun v hv => by
      simp [f', hv, zmod_two_double]
    have hadd := hL_add f f'
    rw [hzero] at hadd
    calc
      L f' = L f + (L f + L f') := by rw [← add_assoc, zmod_two_double, zero_add]
      _ = L f := by rw [← hadd, add_zero]
  have hS' : (∑ e ∈ S', (f' (d e).1 + f' (d e).2)) = L f' := by
    simpa [S'] using hS f'
  have htrim : (∑ e ∈ S' ∩ T, (f' (d e).1 + f' (d e).2)) =
      ∑ e ∈ S', (f' (d e).1 + f' (d e).2) :=
    sum_subset inter_subset_left fun e heS' he => by
      have heF : e ∉ F := by
        rcases mem_union.mp (hS'_sub heS') with heFc | heT
        · exact mem_compl.mp heFc
        · exact absurd (mem_inter.mpr ⟨heS', heT⟩) he
      simp [d, heF, hfb, zmod_two_double]
  have hcore : (∑ e ∈ S' ∩ T, (f (g e).1 + f (g e).2)) =
      ∑ e ∈ S' ∩ T, (f' (d e).1 + f' (d e).2) :=
    sum_congr rfl fun e he => by
      have heF : e ∈ F := hT (mem_inter.mp he).2
      obtain ⟨h1, h2⟩ := hs e heF
      simp [d, f', heF, h1, h2]
  exact hcore.trans (htrim.trans (hS'.trans hLf'))

#print axioms core_parity


/-!
# Parity correction on the third edge set

An even graph has disjoint edge sets `R`, `B`, and `F`.
Three subsets `W 0`, `W 1`, and `W 2` of `F` use each edge one time or less.
The sets `R ∪ W 0` and `B ∪ W 1` are connected.
A subset `T` of `W 2` has the same parity as `R ∪ W 0`.
Then `R ∪ W 0 ∪ T` and its complement are connected and even.
-/

omit [Fintype E] in
private lemma disjoint_of_sum_le_one {W : Fin 3 → Finset E}
    (hu : ∀ e, (∑ j, if e ∈ W j then 1 else 0 : ℕ) ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (W i) (W j) := by
  rw [disjoint_left]
  intro e hi hj
  have h := hu e
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

omit [Fintype V] [DecidableEq V] in
/-- Give an even connected subset that contains `R`, is disjoint from `B`, and has an even connected complement. -/
theorem core_match (R B F T : Finset E)
    (hRF : Disjoint R F) (hBF : Disjoint B F) (hRB : Disjoint R B)
    (he : EvenState g univ)
    (W : Fin 3 → Finset E) (hw : ∀ i, W i ⊆ F)
    (hc0 : Connected g (R ∪ W 0)) (hc1 : Connected g (B ∪ W 1))
    (hu : ∀ e, (∑ i, if e ∈ W i then 1 else 0 : ℕ) ≤ 1)
    (ht : T ⊆ W 2)
    (hpar : ∀ f : V → ZMod 2,
      (∑ e ∈ T, (f (g e).1 + f (g e).2)) =
        ∑ e ∈ R ∪ W 0, (f (g e).1 + f (g e).2)) :
    ∃ X : Finset E, R ⊆ X ∧ B ⊆ Xᶜ ∧ Connected g X ∧ EvenState g X ∧
      Connected g Xᶜ ∧ EvenState g Xᶜ := by
  have hT_sub : T ⊆ F := ht.trans (hw 2)
  have h02 : Disjoint (R ∪ W 0) T := disjoint_union_left.mpr
    ⟨hRF.mono_right hT_sub,
     (disjoint_of_sum_le_one hu (by decide : (0 : Fin 3) ≠ 2)).mono_right ht⟩
  have hXe : EvenState g (R ∪ W 0 ∪ T) := fun f => by
    rw [sum_union h02, hpar f]
    exact zmod_two_double _
  have hB_disj : Disjoint (B ∪ W 1) (R ∪ W 0 ∪ T) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr ?_, ?_⟩,
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr ?_, ?_⟩⟩
    · exact ⟨hRB.symm, hBF.mono_right (hw 0)⟩
    · exact hBF.mono_right hT_sub
    · exact ⟨(hRF.mono_right (hw 1)).symm, disjoint_of_sum_le_one hu (by decide : (1 : Fin 3) ≠ 0)⟩
    · exact (disjoint_of_sum_le_one hu (by decide : (1 : Fin 3) ≠ 2)).mono_right ht
  have hBW1 : B ∪ W 1 ⊆ (R ∪ W 0 ∪ T)ᶜ := hB_disj.le_compl_right
  refine ⟨R ∪ W 0 ∪ T, subset_union_left.trans subset_union_left,
    subset_union_left.trans hBW1, connected_mono hc0 subset_union_left, hXe,
    connected_mono hc1 hBW1, fun f => ?_⟩
  have htot := sum_add_sum_compl (R ∪ W 0 ∪ T) (fun e => f (g e).1 + f (g e).2)
  rw [hXe f, zero_add] at htot
  exact htot.trans (he f)

#print axioms core_match


/-!
# Extension of two colors to connected even graphs

The free edges have their ends in a set `K`.
Each color can reach all vertices with the free edges.
At each vertex in `V ∖ K`, each color has even degree.
-/

/-- Extend the colors if the label counts satisfy the rank condition. -/
theorem rank_extension (K : Finset V) (F R B : Finset E) (r : V) (hr : r ∈ K)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (hR : Connected g (R ∪ F)) (hB : Connected g (B ∪ F))
    (hRF : Disjoint R F) (hBF : Disjoint B F) (hRB : Disjoint R B)
    (he : EvenState g univ)
    (hpar : ∀ f : V → ZMod 2, (∀ v ∈ K, f v = 0) →
      (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 0)
    (hfree : ∀ f : V → Bool, (∀ e ∈ F, f (g e).1 = f (g e).2) →
      ∀ u ∈ K, ∀ v ∈ K, f u = f v)
    (hcost : ∀ f : Fin 3 → V → V,
      (∀ e ∈ R, f 0 (g e).1 = f 0 (g e).2) →
      (∀ e ∈ B, f 1 (g e).1 = f 1 (g e).2) →
      (∑ i, ((K.image (f i)).card - 1)) ≤
        (F.filter fun e => (fun i => f i (g e).1) ≠ fun i => f i (g e).2).card) :
    ∃ X : Finset E, R ⊆ X ∧ B ⊆ Xᶜ ∧ Connected g X ∧ EvenState g X ∧
      Connected g Xᶜ ∧ EvenState g Xᶜ := by
  let b := fun v => if v ∈ K then r else v
  let d := fun e => if e ∈ F then g e else (b (g e).1, b (g e).2)
  let D : Fin 3 → E → V × V := ![g, g, d]
  let S : Fin 3 → Finset E := ![R, B, Fᶜ]
  have hc : ∀ i, Connected (D i) (S i ∪ F) := by
    intro i
    fin_cases i
    · exact hR
    · exact hB
    · exact core_attachments K F R r hr hR hfree
  have hd : ∀ i, ∀ e ∈ F, D i e = g e := by
    intro i e heF
    fin_cases i
    · rfl
    · rfl
    · exact if_pos heF
  obtain ⟨W, hw, hconn, hu⟩ := core_pack K ⟨r, hr⟩ F hs D S hc hd
    (fun f hf => hcost f (hf 0) (hf 1))
  have hzero : ∀ f : V → ZMod 2, (∀ v ∈ K, f v = 0) →
      (∑ e ∈ R ∪ W 0, (f (g e).1 + f (g e).2)) = 0 := by
    intro f hf
    rw [sum_union (hRF.mono_right (hw 0)), hpar f hf, zero_add]
    refine sum_eq_zero fun e heW => ?_
    obtain ⟨hx, hy⟩ := hs e (hw 0 heW)
    rw [hf _ hx, hf _ hy, add_zero]
  obtain ⟨T, ht, hp⟩ := core_parity K F (R ∪ W 0) (W 2) r hr hs hzero (hw 2) (hconn 2)
  exact core_match R B F T hRF hBF hRB he W hw (hconn 0) (hconn 1) hu ht hp

#print axioms rank_extension

/-- Extend the colors if each cut of the core has five or more free edges. -/
theorem core_extension (K : Finset V) (F R B : Finset E) (r : V) (hr : r ∈ K)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (hR : Connected g (R ∪ F)) (hB : Connected g (B ∪ F))
    (hRF : Disjoint R F) (hBF : Disjoint B F) (hRB : Disjoint R B)
    (hE : R ∪ B ∪ F = univ)
    (he : EvenState g univ)
    (hpar : ∀ f : V → ZMod 2, (∀ v ∈ K, f v = 0) →
      (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 0)
    (h5 : ∀ U : Finset V, U.Nonempty → U ⊂ K → 5 ≤ (F ∩ border g U).card) :
    ∃ X : Finset E, R ⊆ X ∧ B ⊆ Xᶜ ∧ Connected g X ∧ EvenState g X ∧
      Connected g Xᶜ ∧ EvenState g Xᶜ := by
  refine rank_extension K F R B r hr hs hR hB hRF hBF hRB he hpar
    (core_constant K F hs fun U hn hU => lt_of_lt_of_le (by decide : 0 < 5) (h5 U hn hU)) fun f h0 h1 => ?_
  exact core_labels K ⟨r, hr⟩ F hs f
    (forced_loss K F R B hs hRF hBF hRB hE he hpar h5 f h0 h1)

/-- Two disjoint edge sets can keep their colors if each cut has five or more free edges. -/
theorem extend_two_colors [Nontrivial V] (R B : Finset E) (hRB : Disjoint R B)
    (he : EvenState g univ)
    (h5 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 5 ≤ ((R ∪ B)ᶜ ∩ border g U).card) :
    ∃ X : Finset E, R ⊆ X ∧ B ⊆ Xᶜ ∧ Connected g X ∧ EvenState g X ∧
      Connected g Xᶜ ∧ EvenState g Xᶜ := by
  let F := (R ∪ B)ᶜ
  have hc : Connected g F := wide_active F h5
  obtain ⟨r⟩ := ‹Nontrivial V›.to_nonempty
  have hd : Disjoint (R ∪ B) F := disjoint_compl_right
  apply core_extension univ F R B r (mem_univ _) (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (connected_mono hc subset_union_right) (connected_mono hc subset_union_right)
    (hd.mono_left subset_union_left) (hd.mono_left subset_union_right) hRB
    (union_compl _) he
  · intro f hf
    simp [show f = 0 from funext fun v => hf v (mem_univ v)]
  · exact fun U hU h => h5 U hU h.ne

#print axioms core_extension
#print axioms extend_two_colors


end
end RailBridge.Uniform
