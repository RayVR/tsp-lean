import CircleLinks

/-!
# Constant values on switched squares

A `Bool` function has the same value at the two ends of each edge.
Then the function has the same value at the two ends of each switched heavy side.
The proof tests the `ZMod 2` edge sum with an odd cut from the forest.
-/

namespace FundamentalMatch

open Finset

private lemma switched_square_sum (g0 g1 f0 f1 : Bool) :
    ((if g0 && f1 then (1 : ZMod 2) else 0) + (if g1 && f1 then 1 else 0)) +
    ((if g0 && f0 then 1 else 0) + (if g1 && f0 then 1 else 0)) =
      if f0 ≠ f1 ∧ g0 ≠ g1 then 1 else 0 := by
  cases g0 <;> cases g1 <;> cases f0 <;> cases f1 <;> decide

/-- If `f` is equal on the two ends of each edge, then `f` is equal on each switched heavy side. -/
theorem switched_constant {I W F E J : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype J]
    {v : (I × Bool × Bool) ≃ W} {pi : W → F}
    (m : E → W × W) (hm : ∀ e, pi (m e).1 = pi (m e).2)
    (S T : Finset I) (D : Finset (I × Bool))
    (b : ↥T → W × W) (hb : ∀ i, (pi (b i).1, pi (b i).2) = squareEnds v pi i.val)
    (hpi : ∀ i t, pi (v (i,t,false)) = pi (v (i,t,true)))
    (hforest : ∀ R ⊆ S, R.Nonempty → ∃ g : F → Bool,
      (∀ i ∈ T, g (squareEnds v pi i).1 = g (squareEnds v pi i).2) ∧
      Odd (R.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (a : J → W × W) (ha : ∀ j, pi (a j).1 = pi (a j).2)
    (heven : ∀ f : W → ZMod 2,
      (∑ e, (f (Sum.elim (linkedEdges v m S T D b) a e).1 +
        f (Sum.elim (linkedEdges v m S T D b) a e).2)) = 0)
    (f : W → Bool) (hf : ∀ e, f (Sum.elim (linkedEdges v m S T D b) a e).1 =
        f (Sum.elim (linkedEdges v m S T D b) a e).2) :
    ∀ i ∈ S, ∀ t, f (v (i,t,false)) = f (v (i,t,true)) := by
  have hlight : ∀ i ∈ S, ∀ d : Bool, f (v (i, false, d)) = f (v (i, true, d)) := fun i hi d =>
    hf (Sum.inl (Sum.inr (Sum.inr (Sum.inl (⟨i, hi⟩, d)))))
  let R : Finset I := S.filter fun i => f (v (i, false, false)) ≠ f (v (i, false, true))
  have hRempty : R = ∅ := by
    by_contra hne
    obtain ⟨g, hgT, hgOdd⟩ := hforest R (filter_subset _ _) (nonempty_iff_ne_empty.mpr hne)
    let phi : W → ZMod 2 := fun p => if g (pi p) && f p then 1 else 0
    have hsum := heven phi
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at hsum
    simp only [linkedEdges, Sum.elim_inl, Sum.elim_inr] at hsum
    have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
    have hM : (∑ e : E, (phi (m e).1 + phi (m e).2)) = 0 :=
      sum_eq_zero fun e _ => by
        have h1 : pi (m e).1 = pi (m e).2 := hm e
        have h2 : f (m e).1 = f (m e).2 := hf (Sum.inl (Sum.inl e))
        simp only [phi, h1, h2]
        exact hadd _
    have hH : (∑ x : ↥(heavySlots S D),
        (phi (v (x.val.1, x.val.2, false)) + phi (v (x.val.1, x.val.2, true)))) = 0 :=
      sum_eq_zero fun x _ => by
        have h1 : pi (v (x.val.1, x.val.2, false)) = pi (v (x.val.1, x.val.2, true)) :=
          hpi x.val.1 x.val.2
        have h2 : f (v (x.val.1, x.val.2, false)) = f (v (x.val.1, x.val.2, true)) :=
          hf (Sum.inl (Sum.inr (Sum.inl x)))
        simp only [phi, h1, h2]
        exact hadd _
    have hT : (∑ i : ↥T, (phi (b i).1 + phi (b i).2)) = 0 :=
      sum_eq_zero fun i _ => by
        have h1 : pi (b i).1 = (squareEnds v pi i.val).1 := congrArg Prod.fst (hb i)
        have h2 : pi (b i).2 = (squareEnds v pi i.val).2 := congrArg Prod.snd (hb i)
        have hg : g (pi (b i).1) = g (pi (b i).2) := by
          rw [h1, h2]
          exact hgT i.val i.property
        have h3 : f (b i).1 = f (b i).2 := hf (Sum.inl (Sum.inr (Sum.inr (Sum.inr i))))
        simp only [phi, hg, h3]
        exact hadd _
    have hA : (∑ j : J, (phi (a j).1 + phi (a j).2)) = 0 :=
      sum_eq_zero fun j _ => by
        have h1 : pi (a j).1 = pi (a j).2 := ha j
        have h2 : f (a j).1 = f (a j).2 := hf (Sum.inr j)
        simp only [phi, h1, h2]
        exact hadd _
    have hS : (∑ x : ↥S × Bool, (phi (v (x.1.val, false, x.2)) + phi (v (x.1.val, true, x.2)))) =
        ((R.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card : ZMod 2) := by
      rw [Fintype.sum_prod_type,
        sum_coe_sort S (fun i => ∑ d : Bool, (phi (v (i, false, d)) + phi (v (i, true, d))))]
      have hterm :
          (∑ i ∈ S, ∑ d : Bool, (phi (v (i, false, d)) + phi (v (i, true, d)))) =
            ∑ i ∈ S, if f (v (i, false, false)) ≠ f (v (i, false, true)) ∧
                g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then (1 : ZMod 2) else 0 := by
        refine sum_congr rfl fun i hi => ?_
        simp only [Fintype.sum_bool, phi, ← hpi i false, ← hpi i true,
          ← hlight i hi false, ← hlight i hi true]
        exact switched_square_sum (g (squareEnds v pi i).1) (g (squareEnds v pi i).2)
          (f (v (i, false, false))) (f (v (i, false, true)))
      rw [hterm, sum_boole, ← filter_filter]
    rw [hM, hH, hT, hA, hS, zero_add, zero_add, add_zero, add_zero] at hsum
    have hev : Even (R.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card :=
      even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp hsum)
    exact (Nat.not_even_iff_odd.mpr hgOdd) hev
  intro i hi t
  have hfalse : f (v (i, false, false)) = f (v (i, false, true)) := by
    by_contra hne
    have hmem : i ∈ R := by simp [R, hi, hne]
    simp [hRempty] at hmem
  cases t
  · exact hfalse
  · rw [← hlight i hi false, ← hlight i hi true]
    exact hfalse

#print axioms switched_constant

end FundamentalMatch
