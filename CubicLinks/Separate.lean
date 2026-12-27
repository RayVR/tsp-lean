import CubicLinks.Blocks
import LinkPairs.Lift

/-!
# The separate budget fails inside each large block

On restriction to a block, the three rows that contain the links
reduce to single perfect matchings. The three internal budgets
cannot pay for the missing connections.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {D : Finset V} {j : Fin 3} {i : I} {e : E} {a : Fin 4}

omit [Fintype V] [Fintype E] in
private theorem three_images (h : 5 ≤ S.card) (g : E → V × V) (w : V → E)
    (hw : ∀ v, (g (w v)).1 = v ∨ (g (w v)).2 = v) : 3 ≤ (S.image w).card := by
  have hu : S ⊆ (S.image w).biUnion (fun e => {(g e).1,(g e).2}) := by
    intro v hv
    refine mem_biUnion.mpr ⟨w v,mem_image_of_mem _ hv,?_⟩
    rcases hw v with he|he <;> simp [he]
  have ht := ((card_le_card hu).trans card_biUnion_le).trans
    (sum_le_sum (g := fun _ => 2) (fun _ _ => card_le_two))
  rw [sum_const,smul_eq_mul] at ht
  omega

omit [Fintype I] in
theorem Blocks.no_internal_budget (h : Blocks g k l) (i : I)
    (hn : 5 ≤ (block l i).card) (Z : Finset E) :
    ¬ LabelBudget g (block l i) k Z := by
  let S := block l i
  choose w hw using fun (j : Fin 3) (v : V) => card_eq_one.mp (h.proper.star v j.succ)
  have ht (j : Fin 3) (v) : w j v ∈ star g v :=
    (mem_inter.mp (show w j v ∈ edges k j.succ ∩ star g v by rw [hw]; simp)).2
  have hl (j) : 3 ≤ (S.image (w j)).card :=
    three_images hn g _ fun v => (star_ends.mp (ht j v)).2
  let P := univ.biUnion fun j => S.image (w j)
  obtain ⟨x,_⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 5) hn)
  let F (r : Fin 3 × Bool) (v) := if r.2 then w r.1 v else w r.1 x
  intro hu
  have hh := hu E P F (by
    rintro ⟨j,b⟩ e he ha
    cases b
    · rfl
    change w j (g e).1 = w j (g e).2
    by_cases ho : (g e).1 = (g e).2
    · rw [ho]
    obtain ⟨hv,hv'⟩ := mem_inside.mp he
    have hp : k e ≠ 0 := fun h' => (h.link e).mp h'
      ((mem_block.mp hv).trans (mem_block.mp hv').symm)
    have hm (t : Fin 3) (v) (hv : (g e).1 = v ∨ (g e).2 = v)
        (hc : k e = t.succ) : w t v = e := by
      have ht : e ∈ edges k t.succ ∩ star g v :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,star_ends.mpr ⟨ho,hv⟩⟩
      rw [hw,mem_singleton] at ht
      exact ht.symm
    have hb : e ∈ P := by
      obtain ⟨t,ht⟩ := (Fin.exists_fin_succ (P := fun a => k e = a)).mp
        ⟨k e,rfl⟩ |>.resolve_left hp
      exact mem_biUnion.mpr ⟨t,mem_univ _,mem_image.mpr
        ⟨_,hv,hm t _ (.inl rfl) ht⟩⟩
    have hc := (true_iff.mp (ha.resolve_right (not_not.mpr hb))).resolve_left hp
    exact (hm j _ (.inl rfl) hc).trans (hm j _ (.inr rfl) hc).symm)
  have hp : (inside g S ∩ (P \ Z)).card ≤ ∑ j, (S.image (w j)).card :=
    (card_le_card (inter_subset_right.trans sdiff_subset)).trans card_biUnion_le
  have he := hh.trans hp
  rw [Fintype.sum_prod_type,mul_sum] at he
  refine (not_lt.mpr he) (sum_lt_sum_of_nonempty univ_nonempty (fun j _ => ?_))
  rw [Fintype.sum_bool]
  have hm : (S.image (w j)).card < 2 * ((S.image (w j)).card - 1) := by
    have := hl j
    omega
  exact hm.trans_le (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))

#print axioms Blocks.no_internal_budget

end
end RailBridge.CubicLinks
