import StripCoverage
import ThetaTour
import TourPermutation

/-!
Parity increases three used rail intervals to four crossings.
The sum of all position cuts is the horizontal path cost.
-/

namespace StripGap

open Finset TSPRealTours SelectedCutTours

noncomputable section

private theorem crossing_eq_filter_length {V : Type*} (s : V → Bool)
    (a : V) (l : List V) (z : V) :
    crossing s a l z = ((arcs a l z).filter fun e => s e.1 != s e.2).length := by
  induction l generalizing a with
  | nil => cases ha : s a <;> cases hz : s z <;> simp [crossing,arcs,ha,hz]
  | cons b l ih =>
      cases ha : s a <;> cases hb : s b <;>
        simp [crossing,arcs_cons,ha,hb,ih b,Nat.add_comm]

private theorem used_count_le_crossing {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (x : Fin h) :
    (∑ i : Fin 3, if used a l a i x then 1 else 0) ≤
      crossing (fun u : CappedRails.City h => decide (u.2.val ≤ x.val)) a l a := by
  let cut : CappedRails.City h → Bool := fun u => decide (u.2.val ≤ x.val)
  let crossingArcs := (arcs a l a).filter fun e => cut e.1 != cut e.2
  let U := (univ : Finset (Fin 3)).filter fun i => used a l a i x = true
  have hex (i : ↑U) : ∃ e ∈ crossingArcs, e.1.1 = i := by
    have hi : used a l a i x = true := (mem_filter.mp i.prop).2
    have hi' : ∃ e ∈ arcs a l a,
        e.1.1 = i ∧ e.2.1 = i ∧
        min e.1.2.val e.2.2.val ≤ x.val ∧
        x.val + 1 ≤ max e.1.2.val e.2.2.val := by
      simpa [used] using of_decide_eq_true hi
    obtain ⟨e,he,hei,hej,hlo,hhi⟩ := hi'
    refine ⟨e,?_,hei⟩
    apply List.mem_filter.mpr
    refine ⟨he,?_⟩
    by_cases hp : e.1.2.val ≤ x.val
    · have hq : ¬e.2.2.val ≤ x.val := by
        intro hq
        omega
      simp [cut,hp,hq]
    · have hq : e.2.2.val ≤ x.val := by
        omega
      simp [cut,hp,hq]
  let f : ↑U → (CappedRails.City h × CappedRails.City h) :=
    fun i => Classical.choose (hex i)
  have hfmem (i : ↑U) : f i ∈ crossingArcs :=
    (Classical.choose_spec (hex i)).1
  have hflane (i : ↑U) : (f i).1.1 = i :=
    (Classical.choose_spec (hex i)).2
  have hfinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    calc
      i.val = (f i).1.1 := (hflane i).symm
      _ = (f j).1.1 := congrArg (fun e => e.1.1) hij
      _ = j.val := hflane j
  have himage : U.attach.image f ⊆ crossingArcs.toFinset := by
    intro e he
    obtain ⟨i,_hi,rfl⟩ := mem_image.mp he
    exact List.mem_toFinset.mpr (hfmem i)
  have hcard : U.card ≤ crossingArcs.length := by
    calc
      U.card = U.attach.card := by simp
      _ = (U.attach.image f).card := (card_image_of_injective _ hfinj).symm
      _ ≤ crossingArcs.toFinset.card := card_le_card himage
      _ ≤ crossingArcs.length := List.toFinset_card_le _
  have hU : U.card = ∑ i : Fin 3, if used a l a i x then 1 else 0 := by
    unfold U
    rw [card_filter]
  rw [← hU,crossing_eq_filter_length]
  exact hcard

private theorem interval_parity {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (x : Fin h) :
    2 * (∑ i : Fin 3, if used a l a i x then 1 else 0) ≤
      2 + crossing (fun u : CappedRails.City h => decide (u.2.val ≤ x.val)) a l a := by
  have hle := used_count_le_crossing a l x
  have hthree : (∑ i : Fin 3, if used a l a i x then 1 else 0) ≤ 3 := by
    rw [Fin.sum_univ_three]
    split <;> split <;> split <;> omega
  have heven := closed_crossing
    (fun u : CappedRails.City h => decide (u.2.val ≤ x.val)) a l
  omega

/-- Parity gives the aggregate three-rail interval bound. -/
theorem parity_bound {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) :
    2 * (∑ x : Fin h, ∑ i : Fin 3, if used a l a i x then 1 else 0) ≤
      2 * h + ∑ x : Fin h,
        crossing (fun u : CappedRails.City h => decide (u.2.val ≤ x.val)) a l a := by
  calc
    2 * (∑ x : Fin h, ∑ i : Fin 3, if used a l a i x then 1 else 0) =
        ∑ x : Fin h, 2 * (∑ i : Fin 3, if used a l a i x then 1 else 0) := by
          rw [Finset.mul_sum]
    _ ≤ ∑ x : Fin h,
        (2 + crossing (fun u : CappedRails.City h =>
          decide (u.2.val ≤ x.val)) a l a) :=
      sum_le_sum fun x _ => interval_parity a l x
    _ = 2 * h + ∑ x : Fin h,
        crossing (fun u : CappedRails.City h => decide (u.2.val ≤ x.val)) a l a := by
      rw [Finset.sum_add_distrib]
      simp
      omega

private theorem arc_cut_sum {h : ℕ} (u v : CappedRails.City h) :
    (∑ x : Fin h,
      if decide (u.2.val ≤ x.val) != decide (v.2.val ≤ x.val) then 1 else 0) =
      Nat.dist u.2.val v.2.val := by
  have hpoint (x : Fin h) :
      (if decide (u.2.val ≤ x.val) != decide (v.2.val ≤ x.val) then 1 else 0) =
        if (u.2.val ≤ x.val ∧ x.val < v.2.val) ∨
          (v.2.val ≤ x.val ∧ x.val < u.2.val) then 1 else 0 := by
    by_cases hu : u.2.val ≤ x.val <;> by_cases hv : v.2.val ≤ x.val <;>
      simp [hu,hv] <;> split_ifs <;> omega
  rw [Finset.sum_congr rfl fun x _ => hpoint x]
  exact ThetaTour.sum_fin_between u.2.val v.2.val h (by omega) (by omega)

private theorem sum_crossing_eq_pathCost_aux {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h) :
    ((∑ x : Fin h,
      crossing (fun u : CappedRails.City h => decide (u.2.val ≤ x.val)) a l z : ℕ) : ℝ) =
      pathCost (fun u v => (Nat.dist u.2.val v.2.val : ℝ)) a l z := by
  induction l generalizing a with
  | nil =>
      simp only [crossing,pathCost]
      exact_mod_cast arc_cut_sum a z
  | cons b l ih =>
      simp only [crossing,pathCost,Finset.sum_add_distrib,Nat.cast_add,ih b]
      have harc :
          ((∑ x : Fin h, if decide (a.2.val ≤ x.val) != decide (b.2.val ≤ x.val)
            then 1 else 0 : ℕ) : ℝ) = Nat.dist a.2.val b.2.val := by
        exact_mod_cast arc_cut_sum a b
      rw [harc]

/-- The sum of the position cut counts is the horizontal path cost. -/
theorem sum_crossing_eq_pathCost {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) :
    ((∑ x : Fin h,
      crossing (fun u : CappedRails.City h => decide (u.2.val ≤ x.val)) a l a : ℕ) : ℝ) =
      pathCost (fun u v => (Nat.dist u.2.val v.2.val : ℝ)) a l a :=
  sum_crossing_eq_pathCost_aux a l a

#print axioms parity_bound
#print axioms sum_crossing_eq_pathCost

end

end StripGap
