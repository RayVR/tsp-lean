import CircleLinks

/-!
# Cut parity of linked edges

The first matching and the switched squares have the same cut count modulo two.
Each deleted heavy edge in `D` has its two ends in one fiber of `U`.
A cut that is constant on these fibers misses each deleted edge.
The outer links in `T` have an even cut count.
Thus, the full edge list has an even cut count.
-/

namespace FundamentalMatch

open Finset FractionalCuts

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {pi : W → F}

private lemma sum_mod_two_eq {α : Type} (s : Finset α) (a b : α → ℕ)
    (h : ∀ x ∈ s, a x % 2 = b x % 2) :
    (∑ x ∈ s, a x) % 2 = (∑ x ∈ s, b x) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := b)]
  congr 1
  exact sum_congr rfl h

private lemma pair_ne_mod_two (a b : Bool) :
    (if a ≠ b then 1 else 0) % 2 = (a.toNat + b.toNat) % 2 := by
  cases a <;> cases b <;> decide

private lemma heavy_square_mod_two (tt tf ft ff : Bool) :
    ((if tf ≠ tt then 1 else 0) + (if ff ≠ ft then 1 else 0)) % 2 =
      ((tt.toNat + tf.toNat) + (ft.toNat + ff.toNat)) % 2 := by
  cases tt <;> cases tf <;> cases ft <;> cases ff <;> decide

private lemma light_square_mod_two (tt tf ft ff : Bool) :
    ((if ft ≠ tt then 1 else 0) + (if ff ≠ tf then 1 else 0)) % 2 =
      ((tt.toNat + tf.toNat) + (ft.toNat + ff.toNat)) % 2 := by
  cases tt <;> cases tf <;> cases ft <;> cases ff <;> decide

omit [DecidableEq W] in
private lemma matching_cut_mod_two {E : Type} [Fintype E] {M : W → W}
    (hM : IsMatching M) (m : E → W × W)
    (hm : ∀ c : W → W → ℝ, (∀ p q, c p q = c q p) →
        (∑ e, c (m e).1 (m e).2) = (∑ p, c p (M p)) / 2)
    (f : W → Bool) :
    (∑ e : E, if f (m e).1 ≠ f (m e).2 then 1 else 0) % 2 =
      (∑ p : W, (f p).toNat) % 2 := by
  have hreal := hm (fun p q => ((f p).toNat : ℝ) + ((f q).toNat : ℝ)) (fun p q => add_comm _ _)
  have hMsum : (∑ p : W, ((f (M p)).toNat : ℝ)) = ∑ p : W, ((f p).toNat : ℝ) :=
    Equiv.sum_comp (hM.1.toPerm) (fun p => ((f p).toNat : ℝ))
  have hrhs : (∑ p : W, (((f p).toNat : ℝ) + ((f (M p)).toNat : ℝ))) / 2 =
      ∑ p : W, ((f p).toNat : ℝ) := by
    rw [sum_add_distrib, hMsum]
    ring
  rw [hrhs] at hreal
  have hnat : (∑ e : E, ((f (m e).1).toNat + (f (m e).2).toNat)) = ∑ p : W, (f p).toNat := by
    apply (Nat.cast_inj (R := ℝ)).mp
    simpa only [Nat.cast_sum, Nat.cast_add] using hreal
  rw [← hnat]
  exact sum_mod_two_eq univ _ _ fun e _ => pair_ne_mod_two (f (m e).1) (f (m e).2)

omit [DecidableEq W] [Fintype F] [DecidableEq F] in
private lemma square_cut_mod_two (U : Finset F) (S : Finset I) (D : Finset (I × Bool))
    (hDS : ∀ x ∈ D, x.1 ∉ S)
    (hd : ∀ x ∈ D, pi (v (x.1, x.2, false)) ∈ U)
    (hpi : ∀ i t, pi (v (i, t, false)) = pi (v (i, t, true)))
    (f : W → Bool) (g : F → Bool) (hg : ∀ p, pi p ∈ U → g (pi p) = f p) :
    ((∑ x : ↥(heavySlots S D),
        if f (v (x.val.1, x.val.2, false)) ≠ f (v (x.val.1, x.val.2, true)) then 1 else 0) +
      (∑ x : ↥S × Bool,
        if f (v (x.1.val, false, x.2)) ≠ f (v (x.1.val, true, x.2)) then 1 else 0)) % 2 =
      (∑ p : W, (f p).toNat) % 2 := by
  let heavyTerm (x : I × Bool) : ℕ :=
    if f (v (x.1, x.2, false)) ≠ f (v (x.1, x.2, true)) then 1 else 0
  let lightTerm (i : I) (d : Bool) : ℕ :=
    if f (v (i, false, d)) ≠ f (v (i, true, d)) then 1 else 0
  have hDzero : ∀ x ∈ D, heavyTerm x = 0 := by
    intro x hx
    have h0 : pi (v (x.1, x.2, false)) ∈ U := hd x hx
    have h1 : pi (v (x.1, x.2, true)) ∈ U := hpi x.1 x.2 ▸ h0
    have heq : f (v (x.1, x.2, false)) = f (v (x.1, x.2, true)) := by
      rw [← hg _ h0, ← hg _ h1, hpi x.1 x.2]
    simp [heavyTerm, heq]
  have hsub : D ⊆ univ.filter fun x : I × Bool => x.1 ∉ S := by
    intro x hx
    simp [hDS x hx]
  have hsdiff : (univ.filter fun x : I × Bool => x.1 ∉ S) \ D = heavySlots S D := by
    ext x
    simp [heavySlots]
  have hHsum :
      (∑ x : ↥(heavySlots S D), heavyTerm x.val) =
        ∑ i : I, if i ∉ S then ∑ t : Bool, heavyTerm (i, t) else 0 := by
    rw [sum_coe_sort (heavySlots S D) heavyTerm]
    have hsd := sum_sdiff (f := heavyTerm) hsub
    rw [hsdiff, sum_eq_zero hDzero, add_zero] at hsd
    rw [hsd, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  have hLsum :
      (∑ x : ↥S × Bool, lightTerm x.1.val x.2) =
        ∑ i : I, if i ∈ S then ∑ d : Bool, lightTerm i d else 0 := by
    rw [Fintype.sum_prod_type, sum_coe_sort S (fun i => ∑ d : Bool, lightTerm i d),
      ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  have hHL :
      (∑ x : ↥(heavySlots S D), heavyTerm x.val) + (∑ x : ↥S × Bool, lightTerm x.1.val x.2) =
        ∑ i : I, if i ∈ S then ∑ d : Bool, lightTerm i d else ∑ t : Bool, heavyTerm (i, t) := by
    rw [hHsum, hLsum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  have hWsum :
      (∑ p : W, (f p).toNat) = ∑ i : I, ∑ t : Bool, ∑ d : Bool, (f (v (i, t, d))).toNat := by
    rw [← Equiv.sum_comp v (fun p => (f p).toNat)]
    simp only [Fintype.sum_prod_type]
  rw [hHL, hWsum]
  refine sum_mod_two_eq univ _ _ fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, lightTerm, Fintype.sum_bool]
    exact light_square_mod_two _ _ _ _
  · simp only [hi, ↓reduceIte, heavyTerm, Fintype.sum_bool]
    exact heavy_square_mod_two _ _ _ _

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] in
private lemma link_cut_even (U : Finset F) (T : Finset I)
    (hT : ∀ i ∈ T, (squareEnds v pi i).1 ∈ U ∧ (squareEnds v pi i).2 ∈ U)
    (heven : ∀ g : F → Bool,
      Even (T.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (b : ↥T → W × W) (hb : ∀ i, (pi (b i).1, pi (b i).2) = squareEnds v pi i.val)
    (f : W → Bool) (g : F → Bool) (hg : ∀ p, pi p ∈ U → g (pi p) = f p) :
    Even (∑ i : ↥T, if f (b i).1 ≠ f (b i).2 then 1 else 0) := by
  have heq :
      (∑ i : ↥T, if f (b i).1 ≠ f (b i).2 then 1 else 0) =
        (T.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card := by
    rw [card_filter, ← sum_coe_sort T]
    refine sum_congr rfl fun i _ => ?_
    have h1 : pi (b i).1 = (squareEnds v pi i.val).1 := congrArg Prod.fst (hb i)
    have h2 : pi (b i).2 = (squareEnds v pi i.val).2 := congrArg Prod.snd (hb i)
    have hu := hT i.val i.property
    have hf1 : f (b i).1 = g (squareEnds v pi i.val).1 := by
      rw [← h1, hg _ (h1 ▸ hu.1)]
    have hf2 : f (b i).2 = g (squareEnds v pi i.val).2 := by
      rw [← h2, hg _ (h2 ▸ hu.2)]
    rw [hf1, hf2]
  rw [heq]
  exact heven g

omit [DecidableEq W] [Fintype F] [DecidableEq F] in
/-- The full edge list has an even cut count when `f` equals `g ∘ pi` above `U`. -/
theorem linked_even {E : Type} [Fintype E] {M : W → W}
    (hM : IsMatching M) (m : E → W × W)
    (hm : ∀ c : W → W → ℝ, (∀ p q, c p q = c q p) →
        (∑ e, c (m e).1 (m e).2) = (∑ p, c p (M p)) / 2)
    (U : Finset F) (S T : Finset I) (D : Finset (I × Bool))
    (hDS : ∀ x ∈ D, x.1 ∉ S)
    (hd : ∀ x ∈ D, pi (v (x.1,x.2,false)) ∈ U)
    (hT : ∀ i ∈ T, (squareEnds v pi i).1 ∈ U ∧ (squareEnds v pi i).2 ∈ U)
    (heven : ∀ g : F → Bool, Even (T.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (b : ↥T → W × W) (hb : ∀ i, (pi (b i).1, pi (b i).2) = squareEnds v pi i.val)
    (hpi : ∀ i t, pi (v (i,t,false)) = pi (v (i,t,true)))
    (f : W → Bool) (g : F → Bool) (hg : ∀ p, pi p ∈ U → g (pi p) = f p) :
    Even (univ.filter fun e => f (linkedEdges v m S T D b e).1 ≠ f (linkedEdges v m S T D b e).2).card := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [linkedEdges, Sum.elim_inl, Sum.elim_inr]
  have h1 := matching_cut_mod_two hM m hm f
  have h2 := square_cut_mod_two (v := v) (pi := pi) U S D hDS hd hpi f g hg
  have h3 := Nat.even_iff.mp (link_cut_even (v := v) (pi := pi) U T hT heven b hb f g hg)
  rw [Nat.even_iff]
  omega

#print axioms linked_even

end FundamentalMatch
