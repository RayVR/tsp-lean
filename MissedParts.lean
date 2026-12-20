import JointRankLaw
import PartitionCharge

/-!
# A sum bound on missed parts

The proof adds the cut bounds over all blocks of a vertex map. Each edge adds zero when its two
ends are in the same block. When the two ends are in different blocks, the edge adds its budget
two times.
-/

namespace RailBridge

open Finset

variable {R V E : Type} [Fintype R] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]

omit [Nonempty V] in
/-- Sum the cut term of one edge over all blocks of a vertex map. -/
lemma sum_edge_cut (f : V → V) (u v : V) (c : ℝ) :
    (∑ j ∈ univ.image f,
      if u ∈ univ.filter (fun w => f w = j) ↔ v ∈ univ.filter (fun w => f w = j)
      then (0 : ℝ) else c) =
    if f u = f v then 0 else c + c := by
  by_cases h : f u = f v
  · rw [if_pos h]
    exact sum_eq_zero fun j _ => by simp [h]
  · rw [if_neg h]
    have hterm (j : V) :
        (if u ∈ univ.filter (fun w => f w = j) ↔ v ∈ univ.filter (fun w => f w = j)
          then (0 : ℝ) else c) =
        (if j = f u then c else 0) + (if j = f v then c else 0) := by
      by_cases hju : j = f u
      · subst hju
        simp [h, Ne.symm h]
      · by_cases hjv : j = f v
        · subst hjv
          simp [h, Ne.symm h]
        · simp [hju, hjv, Ne.symm hju, Ne.symm hjv]
    rw [sum_congr rfl (fun j _ => hterm j), sum_add_distrib,
      sum_ite_eq', sum_ite_eq',
      if_pos (mem_image_of_mem f (mem_univ u)),
      if_pos (mem_image_of_mem f (mem_univ v))]

omit [Nonempty V] in
/-- Sum the weights of missed parts over all blocks of a vertex map. -/
theorem sum_missed_parts (g : E → V × V) (U : R → Finset V) (p : R → ℝ)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (d : V → ℝ) (hd : (∑ v, d v) ≤ ∑ s, if U s = ∅ then p s else 0)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      (∑ s, if Disjoint A (U s) then p s else 0) ≤
        (∑ e, if (g e).1 ∈ A ↔ (g e).2 ∈ A then 0 else b e) / 2 + ∑ i ∈ A, d i)
    (P : Finset E) (f : V → V) (hf : ∀ e ∉ P, f (g e).1 = f (g e).2)
    (hsize : 1 < (univ.image f).card) :
    (∑ j ∈ univ.image f, ∑ s, if Disjoint (univ.filter fun v => f v = j) (U s) then p s else 0)
      ≤ (∑ e ∈ P, b e) + ∑ s, if U s = ∅ then p s else 0 := by
  let B := univ.image f
  let A : V → Finset V := fun j => univ.filter fun v => f v = j
  have hne (j : V) (hj : j ∈ B) : (A j).Nonempty := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hj
    exact ⟨v, by simp [A]⟩
  have hcne (j : V) : (A j)ᶜ.Nonempty := by
    obtain ⟨k, hk, hkj⟩ := exists_ne_of_one_lt_card hsize j
    obtain ⟨w, _, rfl⟩ := mem_image.mp hk
    exact ⟨w, by simp [A, hkj]⟩
  have hbound :
      (∑ j ∈ B, ∑ s, if Disjoint (A j) (U s) then p s else 0) ≤
        (∑ j ∈ B, (∑ e, if (g e).1 ∈ A j ↔ (g e).2 ∈ A j then 0 else b e) / 2) +
          ∑ j ∈ B, ∑ i ∈ A j, d i := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun j hj => hcut (A j) (hne j hj) (hcne j)
  have hcut_sum :
      (∑ j ∈ B, (∑ e, if (g e).1 ∈ A j ↔ (g e).2 ∈ A j then 0 else b e) / 2) ≤
        ∑ e ∈ P, b e := by
    rw [← sum_div, sum_comm]
    have heq :
        (∑ e, ∑ j ∈ B, if (g e).1 ∈ A j ↔ (g e).2 ∈ A j then 0 else b e) / 2 =
          ∑ e, if f (g e).1 = f (g e).2 then 0 else b e := by
      rw [sum_div]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_edge_cut f (g e).1 (g e).2 (b e)]
      split_ifs <;> ring
    rw [heq]
    calc
      (∑ e, if f (g e).1 = f (g e).2 then 0 else b e)
          ≤ ∑ e, if e ∈ P then b e else 0 := by
        refine sum_le_sum fun e _ => ?_
        by_cases he : e ∈ P
        · rw [if_pos he]
          split_ifs
          · exact hb e
          · exact le_rfl
        · rw [if_neg he, if_pos (hf e he)]
      _ = ∑ e ∈ P, b e := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hd_sum : (∑ j ∈ B, ∑ i ∈ A j, d i) = ∑ v, d v :=
    sum_fiberwise_of_maps_to (g := f) (t := B) (fun v hv => mem_image_of_mem f hv) d
  exact hbound.trans (add_le_add hcut_sum (hd_sum ▸ hd))

#print axioms sum_missed_parts

end RailBridge
