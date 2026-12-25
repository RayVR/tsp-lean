import SquarePacking

/-!
# A partition bound at a connected set

Two labels can change only on paid edges. A third label can also
change on spokes that are not in the auxiliary graph.
The common refinement counts one incidence for a cell at the root
and three for each other cell.
-/

namespace RailBridge.Binary

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {P H T : Finset E} {r : V}

omit [Fintype E] [DecidableEq E] in
private theorem image_cells (l m : V → V) (r : V) :
    let L := fun v => (l v, m v)
    let A := (univ.image L).erase (L r)
    2 * ((univ.image l).card - 1) + ((univ.image m).card - 1) ≤
      ∑ j ∈ A, (1 + if j.1 ≠ l r then 2 else 0 : ℕ) := by
  intro L A
  let U := A.filter fun j => j.1 ≠ l r
  have hl : (univ.image l).card - 1 ≤ U.card := by
    rw [← card_erase_of_mem (mem_image_of_mem l (mem_univ r))]
    refine le_trans (card_le_card (t := U.image Prod.fst) ?_) card_image_le
    intro z hz
    obtain ⟨hn,hz⟩ := mem_erase.mp hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    have h : L v ≠ L r := fun he => hn (congrArg Prod.fst he)
    exact mem_image.mpr ⟨L v,mem_filter.mpr
      ⟨mem_erase.mpr ⟨h,mem_image_of_mem L (mem_univ _)⟩,hn⟩,rfl⟩
  have hm : (univ.image m).card - 1 ≤ A.card := by
    have he : univ.image m = (univ.image L).image Prod.snd := by rw [image_image]; rfl
    rw [he,show A.card = _ from card_erase_of_mem (mem_image_of_mem L (mem_univ r))]
    exact Nat.sub_le_sub_right card_image_le 1
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const]
  simp only [smul_eq_mul,mul_one]
  change _ ≤ A.card + U.card * 2
  omega

/-- The first partition has weight two. The second has weight one.
An edge with a root end in the refinement costs only one unit. -/
theorem core_partition
    (h3 : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      3 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (ht : Connected g (T ∪ H))
    (l m : V → V)
    (hl : ∀ e ∉ P, l (g e).1 = l (g e).2)
    (hm : ∀ e ∈ T ∪ H, e ∉ P → m (g e).1 = m (g e).2)
    (hroot : ∀ e ∉ H, (l (g e).1 = l r ∧ m (g e).1 = m r) ∨
       (l (g e).2 = l r ∧ m (g e).2 = m r)) :
    2 * ((univ.image l).card - 1) + ((univ.image m).card - 1) ≤
      ∑ e ∈ P, if e ∈ H then 2 else 1 := by
  let L := fun v => (l v, m v)
  let A := (univ.image L).erase (L r)
  let pay (j : V × V) (e : E) : ℕ :=
    (if L (g e).1 = j then 1 else 0) + (if L (g e).2 = j then 1 else 0)
  have paid (j : V × V) (s : Finset E)
      (hs : ∀ e ∈ s, decide (L (g e).1 = j) ≠ decide (L (g e).2 = j) → e ∈ P) :
      (s.filter fun e => decide (L (g e).1 = j) ≠ decide (L (g e).2 = j)).card ≤
        ∑ e ∈ P, pay j e := by
    let D := s.filter fun e => decide (L (g e).1 = j) ≠ decide (L (g e).2 = j)
    have hd : D ⊆ P := fun e he => hs e (mem_filter.mp he).1 (mem_filter.mp he).2
    refine le_trans (b := ∑ e ∈ D, pay j e) ?_ (sum_le_sum_of_subset hd)
    rw [show D.card = ∑ _e ∈ D, 1 by simp]
    refine sum_le_sum fun e he => ?_
    have he := (mem_filter.mp he).2
    unfold pay
    by_cases h : L (g e).1 = j
    · rw [if_pos h]; omega
    have h' : L (g e).2 = j := by simpa [h] using he
    rw [if_pos h']; omega
  have lower (j : V × V) (hj : j ∈ A) :
      (1 + if j.1 ≠ l r then 2 else 0 : ℕ) ≤ ∑ e ∈ P, pay j e := by
    obtain ⟨hn,hin⟩ := mem_erase.mp hj
    obtain ⟨v,_,hv⟩ := mem_image.mp hin
    let f := fun x => decide (L x = j)
    have hne : f v ≠ f r := by simp [f,hv,Ne.symm hn]
    split
    next h =>
      refine (h3 f ⟨v,r,hne⟩).trans (paid j univ ?_)
      intro e _ he
      refine by_contra fun hep => ?_
      apply he
      by_cases hi : e ∈ H
      · rw [show L (g e).1 = L (g e).2 from Prod.ext (hl e hep) (hm e (mem_union_right _ hi) hep)]
      have h1 : l (g e).1 = l r := (hroot e hi).elim And.left (fun hu => (hl e hep).trans hu.1)
      have h2 : l (g e).2 = l r := (hl e hep).symm.trans h1
      have hm1 : L (g e).1 ≠ j := fun eq => h ((congrArg Prod.fst eq).symm.trans h1)
      have hm2 : L (g e).2 ≠ j := fun eq => h ((congrArg Prod.fst eq).symm.trans h2)
      simp [hm1,hm2]
    refine le_trans ?_ (paid j (T ∪ H) ?_)
    · apply card_pos.mpr
      refine by_contra fun hem => ?_
      apply hne
      apply ht f
      intro e he
      refine by_contra fun hn' => ?_
      exact hem ⟨e,mem_filter.mpr ⟨he,hn'⟩⟩
    intro e hi he
    refine by_contra fun hep => ?_
    exact he (by rw [show L (g e).1 = L (g e).2 from Prod.ext (hl e hep) (hm e hi hep)])
  refine (image_cells l m r).trans ((sum_le_sum lower).trans ?_)
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  simp only [pay,sum_add_distrib,sum_ite_eq]
  have hn : L r ∉ A := not_mem_erase _ _
  by_cases h : e ∈ H
  · rw [if_pos h]
    split_ifs <;> omega
  rw [if_neg h]
  rcases hroot e h with h|h
  · rw [show L (g e).1 = L r from Prod.ext h.1 h.2,if_neg hn]
    split <;> omega
  rw [show L (g e).2 = L r from Prod.ext h.1 h.2,if_neg hn]
  split <;> omega

#print axioms core_partition

end RailBridge.Binary
