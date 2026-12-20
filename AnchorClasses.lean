import AnchorRank
import PartitionCharge

/-!
# Unit fee decrease from new label pairs

Each vertex in `D` has a different label for `h`.
No vertex in the complement of `M` has one of these labels.
If you add the pairs `(v, u v)` for all `v` in `D`, the unit fee decreases by `D.card` or more.
-/

namespace RailBridge
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each vertex `v` in `D` gives a pair `(v, u v)` to a vertex in the complement of `M`.
These pairs decrease the unit fee by `D.card` or more. -/
theorem anchor_fee (h : V → V) (M D : Finset V) (u : V → V) (X : Finset (V × V))
    (hx : ∀ e ∈ X, e.1 ∉ M ∧ e.2 ∉ M)
    (hu : ∀ v ∈ D, u v ∉ M)
    (hd : D.image h ⊆ ((univ.image h) \ ((univ \ M).image h)))
    (hi : Set.InjOn h (D : Set V)) :
    fee id (fun _ => 1) ((X ∪ univ.filter (fun e : V × V => h e.1 = h e.2)) ∪ (D.image fun v => (v, u v))) ≤
      fee id (fun _ => 1) (X ∪ univ.filter (fun e : V × V => h e.1 = h e.2)) - D.card := by
  let B : Finset (V × V) := X ∪ univ.filter (fun e : V × V => h e.1 = h e.2)
  change fee id (fun _ => 1) (B ∪ D.image fun v => (v, u v)) ≤ fee id (fun _ => 1) B - D.card
  induction D using Finset.induction_on with
  | empty =>
    simp
  | @insert d D' hdmem ih =>
    have hu' : ∀ v ∈ D', u v ∉ M := fun v hv => hu v (mem_insert_of_mem hv)
    have hd' : D'.image h ⊆ (univ.image h) \ ((univ \ M).image h) :=
      (image_subset_image (subset_insert d D')).trans hd
    have hi' : Set.InjOn h (D' : Set V) :=
      hi.mono (by exact_mod_cast subset_insert d D')
    have hih := ih hu' hd' hi'
    have hnotM : ∀ v, v ∉ M → h v ≠ h d := by
      intro v hv hEq
      have hd_mem : h d ∈ (univ.image h) \ ((univ \ M).image h) :=
        hd (mem_image_of_mem h (mem_insert_self d D'))
      have hv_mem : h v ∈ (univ \ M).image h :=
        mem_image_of_mem h (mem_sdiff.mpr ⟨mem_univ v, hv⟩)
      exact (mem_sdiff.mp hd_mem).2 (hEq ▸ hv_mem)
    let l : V → V := fun v => if h v = h d then d else u d
    let Z : Finset (V × V) := B ∪ D'.image fun v => (v, u v)
    have hl : ∀ e ∈ Z, l e.1 = l e.2 := by
      intro e he
      rcases mem_union.mp he with heB | heD
      · rcases mem_union.mp heB with heX | heF
        · obtain ⟨h1, h2⟩ := hx e heX
          simp [l, hnotM e.1 h1, hnotM e.2 h2]
        · have heq : h e.1 = h e.2 := (mem_filter.mp heF).2
          simp [l, heq]
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp heD
        have hvne : h v ≠ h d := fun hEq =>
          hdmem ((hi (mem_insert_of_mem hv) (mem_insert_self d D') hEq) ▸ hv)
        have hune : h (u v) ≠ h d := hnotM (u v) (hu' v hv)
        simp [l, hvne, hune]
    have hstep := unit_gain (X := Z) l hl (d, u d)
    have hudne : h (u d) ≠ h d := hnotM (u d) (hu d (mem_insert_self d D'))
    have hldne : l d ≠ l (u d) := by
      have hne : d ≠ u d := fun hEq => hudne (congrArg h hEq.symm)
      simpa [l, hudne] using hne
    rw [if_neg hldne] at hstep
    have hins : B ∪ (insert d D').image (fun v => (v, u v)) = insert (d, u d) Z := by
      simp [Z, image_insert, union_insert]
    rw [hins, card_insert_of_not_mem hdmem, Nat.cast_add, Nat.cast_one]
    linarith

#print axioms anchor_fee

end RailBridge

/-!
# Edge density from cuts of the other vertices

Each label has a vertex in the complement of `M`.
A cut bound on this complement controls the count of cross edges after removal of `D`.
-/

namespace RailBridge
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Removal of `D` decreases the count of cross edges by at most `D.card`. -/
theorem anchor_density (g : V → V × V) (h : V → V) (M D : Finset V) (u : V → V)
    (X : Finset (V × V))
    (hc : ∀ b : V → Bool, (∀ e ∈ X, b e.1 = b e.2) →
      (∃ v ∉ M, ∃ w ∉ M, b v ≠ b w) →
      4 ≤ (univ.filter fun e => b (g e).1 ≠ b (g e).2).card)
    (hu : ∀ v ∈ D, u v ∉ M)
    (hd : ((univ.image h) \ ((univ \ M).image h)) ⊆ D.image h)
    (l : V → V) (hl : ∀ e ∈ (X ∪ univ.filter (fun e : V × V => h e.1 = h e.2)) ∪ (D.image fun v => (v, u v)), l e.1 = l e.2) :
    (2 : ℝ) * ((((univ.image l).card - 1 : ℕ) : ℝ) - ((D.card - 2 : ℕ) : ℝ) / 2) ≤
      (((univ \ D).filter fun e => l (g e).1 ≠ l (g e).2).card : ℝ) := by
  by_cases hcard : (univ.image l).card ≤ 1
  · have hzero : (univ.image l).card - 1 = 0 := Nat.sub_eq_zero_of_le hcard
    rw [hzero]
    have hD : (0 : ℝ) ≤ ((D.card - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrhs : (0 : ℝ) ≤ (((univ \ D).filter fun e => l (g e).1 ≠ l (g e).2).card : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hrep : ∀ x : V, ∃ v ∉ M, l v = l x := by
    intro x
    by_cases hx : h x ∈ (univ \ M).image h
    · obtain ⟨v, hv, hvh⟩ := mem_image.mp hx
      refine ⟨v, (mem_sdiff.mp hv).2, ?_⟩
      exact hl (v, x) (mem_union_left _ (mem_union_right _ (by simp [hvh])))
    · have hmem : h x ∈ (univ.image h) \ ((univ \ M).image h) :=
        mem_sdiff.mpr ⟨mem_image_of_mem h (mem_univ x), hx⟩
      obtain ⟨d, hdD, hdh⟩ := mem_image.mp (hd hmem)
      refine ⟨u d, hu d hdD, ?_⟩
      have h1 : l d = l (u d) :=
        hl (d, u d) (mem_union_right _ (mem_image_of_mem (fun v => (v, u v)) hdD))
      have h2 : l d = l x :=
        hl (d, x) (mem_union_left _ (mem_union_right _ (by simp [hdh])))
      exact h1.symm.trans h2
  have hpe : 4 * (univ.image l).card ≤
      2 * (univ.filter fun e => l (g e).1 ≠ l (g e).2).card + ∑ _ : V, (0 : ℕ) := by
    refine partition_edges g l 4 (fun _ => 0) ?_ (lt_of_not_ge hcard)
    intro j hj ⟨i, hi⟩
    simp only [sum_const_zero, add_zero]
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    obtain ⟨v, hvM, hlv⟩ := hrep x
    obtain ⟨w, hwM, hlw⟩ := hrep i
    refine hc (fun z => decide (l z = l x)) ?_ ⟨v, hvM, w, hwM, ?_⟩
    · intro e he
      have hle : l e.1 = l e.2 := hl e (mem_union_left _ (mem_union_left _ he))
      simp [hle]
    · simp [hlv, hlw, hi]
  have hdrop : (univ.filter fun e => l (g e).1 ≠ l (g e).2).card ≤
      ((univ \ D).filter fun e => l (g e).1 ≠ l (g e).2).card + D.card := by
    calc (univ.filter fun e => l (g e).1 ≠ l (g e).2).card
        ≤ (((univ \ D).filter fun e => l (g e).1 ≠ l (g e).2) ∪ D).card := by
          refine card_le_card fun e he => ?_
          by_cases heD : e ∈ D
          · exact mem_union_right _ heD
          · exact mem_union_left _
              (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ e, heD⟩, (mem_filter.mp he).2⟩)
      _ ≤ ((univ \ D).filter fun e => l (g e).1 ≠ l (g e).2).card + D.card :=
          card_union_le _ _
  have hnat : 2 * ((univ.image l).card - 1) ≤
      ((univ \ D).filter fun e => l (g e).1 ≠ l (g e).2).card + (D.card - 2) := by
    simp only [sum_const_zero, add_zero] at hpe
    omega
  have hreal : (2 : ℝ) * (((univ.image l).card - 1 : ℕ) : ℝ) ≤
      (((univ \ D).filter fun e => l (g e).1 ≠ l (g e).2).card : ℝ) + ((D.card - 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

#print axioms anchor_density

end RailBridge

/-!
# First choices at classes with no base edge

Select one vertex in each class that has no vertex in the base set.
First use the choices at these vertices. Then use all other choices.
-/

namespace RailBridge
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Divide the choices on two complementary sets of vertices. -/
theorem split_choices (D : Finset V) (f : Finset V → ℝ) :
    (∑ σ, f σ) = ∑ τ ∈ D.powerset, ∑ T ∈ (univ \ D).powerset, f (τ ∪ T) := by
  rw [← sum_product' _ _ (fun τ T => f (τ ∪ T))]
  refine sum_bij' (fun σ _ => (σ ∩ D, σ \ D)) (fun x _ => x.1 ∪ x.2)
    (fun σ _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (sdiff_subset_sdiff (subset_univ σ) (Subset.refl D))⟩)
    (fun _ _ => mem_univ _) (fun σ _ => ?_) (fun x hx => ?_) (fun σ _ => ?_)
  · exact (union_comm _ _).trans (sdiff_union_inter σ D)
  · obtain ⟨hs, ht⟩ := mem_product.mp hx
    have h1 := mem_powerset.mp hs
    have h2 := mem_powerset.mp ht
    apply Prod.ext
    · change (x.1 ∪ x.2) ∩ D = x.1
      ext v
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨h, hd⟩ => h.resolve_right (fun h' => (mem_sdiff.mp (h2 h')).2 hd),
        fun h => ⟨.inl h, h1 h⟩⟩
    · change (x.1 ∪ x.2) \ D = x.2
      ext v
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨h, hd⟩ => h.resolve_left (fun h' => hd (h1 h')),
        fun h => ⟨.inr h, (mem_sdiff.mp (h2 h)).2⟩⟩
  · exact congrArg f ((sdiff_union_inter σ D).symm.trans (union_comm _ _))

variable [Nonempty V]

theorem choose_missing (h : V → V) (M : Finset V) :
    ∃ D ⊆ M, D.image h = ((univ.image h) \ ((univ \ M).image h)) ∧ Set.InjOn h (D : Set V) := by
  let B := ((univ.image h) \ ((univ \ M).image h))
  have hi (b : V) (hb : b ∈ B) : h (Function.invFun h b) = b := by
    obtain ⟨v, _, hv⟩ := mem_image.mp (mem_sdiff.mp hb).1
    exact Function.invFun_eq ⟨v, hv⟩
  refine ⟨B.image (Function.invFun h), ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    by_contra he
    exact (mem_sdiff.mp hb).2
      (mem_image.mpr ⟨_, mem_sdiff.mpr ⟨mem_univ _, he⟩, hi b hb⟩)
  · rw [image_image]
    exact image_congr hi |>.trans image_id
  · intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    rw [hi a ha, hi b hb] at huv
    rw [huv]

#print axioms split_choices
#print axioms choose_missing

end RailBridge
