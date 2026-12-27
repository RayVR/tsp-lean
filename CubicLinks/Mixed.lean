import CubicLinks.Blocks

/-!
# Each other matching crosses a mixed block at least twice

Fix a binary cut constant along one internal color. The other
two colors must each cross inside a mixed block. They do so
an even number of times.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {D : Finset V} {j : Fin 3} {i : I} {e : E} {a : Fin 4}

variable {f : V → Bool} {r : Fin 3}

omit [Fintype I] in
private theorem local_edges (h : Blocks g k l) (i : I) (r : Fin 3) (f : V → Bool) :
    edges k r.succ ∩ border g ((block l i).filter fun v => f v) =
      (edges k r.succ ∩ changes g f) ∩ inside g (block l i) := by
  ext e
  by_cases hc : e ∈ edges k r.succ
  · have hn : k e ≠ 0 := (mem_filter.mp hc).2 ▸ Fin.succ_ne_zero _
    have he : l (g e).1 = l (g e).2 := of_not_not (mt (h.link e).mpr hn)
    simp only [mem_inter,hc,true_and,mem_border,mem_filter,mem_block,mem_inside,he,changes,mem_univ]
    cases f (g e).1 <;> cases f (g e).2 <;> simp
  simp [hc]

private theorem third (j r : Fin 3) (h : r ≠ j) :
    ∃ t : Fin 3, ∀ c : Fin 4, c ≠ 0 → c ≠ t.succ → c ≠ j.succ → c = r.succ := by
  revert j r
  decide

omit [Fintype I] in
theorem Mixed.twice (hm : Mixed l f i) (h : Blocks g k l)
    (hf : ∀ e, k e = j.succ → f (g e).1 = f (g e).2) (hr : r ≠ j) :
    2 ≤ ((edges k r.succ ∩ changes g f) ∩ inside g (block l i)).card := by
  let U := (block l i).filter fun v => f v
  have hz : edges k j.succ ∩ border g U = ∅ := by
    rw [show edges k j.succ ∩ border g U = _ from local_edges h i j f]
    by_contra hn
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨ha,hb⟩ := mem_inter.mp (mem_inter.mp he).1
    exact (mem_filter.mp hb).2 (hf e (mem_filter.mp ha).2)
  have hu : Even U.card := by
    rw [even_iff_two_dvd,← ZMod.natCast_zmod_eq_zero_iff_dvd,
      ← h.proper.color_mod_two U j.succ,hz,card_empty,Nat.cast_zero]
  obtain ⟨m,he⟩ := h.proper.color_parity hu r.succ
  rw [show edges k r.succ ∩ border g U = _ from local_edges h i r f] at he
  obtain ⟨t,ht⟩ := third _ _ hr
  obtain ⟨e,hi,ha,hz,hd⟩ := hm.edge h t
  have hl := ht (k e) hz hd (mt (hf e) (mem_filter.mp ha).2)
  have hp : 0 < ((edges k r.succ ∩ changes g f) ∩ inside g (block l i)).card :=
    card_pos.mpr ⟨e,mem_inter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,ha⟩,hi⟩⟩
  omega

omit [Fintype I] in
theorem Mixed.four (hm : Mixed l f i) (h : Blocks g k l)
    (hf : ∀ e, k e = j.succ → f (g e).1 = f (g e).2) : 4 ≤ (changes g f).card := by
  obtain ⟨r,s,hr,hs,hn⟩ : ∃ r s : Fin 3, r ≠ j ∧ s ≠ j ∧ r ≠ s := by
    clear hf
    revert j
    decide
  have hw (t : Fin 3) (ht : t ≠ j) : 2 ≤ (edges k t.succ ∩ changes g f).card :=
    (hm.twice h hf ht).trans (card_le_card inter_subset_left)
  have hd : Disjoint (edges k r.succ ∩ changes g f) (edges k s.succ ∩ changes g f) :=
    disjoint_left.mpr fun _ ha hb => hn (Fin.succ_injective _ (((mem_filter.mp
      (mem_inter.mp ha).1).2).symm.trans (mem_filter.mp (mem_inter.mp hb).1).2))
  have hs' := Nat.add_le_add (hw r hr) (hw s hs)
  rw [← card_union_of_disjoint hd] at hs'
  exact hs'.trans (card_le_card (union_subset inter_subset_right inter_subset_right))

#print axioms Mixed.twice
#print axioms Mixed.four

end
end RailBridge.CubicLinks
