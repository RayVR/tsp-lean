import CubicLinks.Trees

/-!
# The exact test for all six rows

Each of the three rows that omit the links uses the link budget.
Rotate the three internal colors to pay for the three other rows.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {D : Finset V} {j : Fin 3} {i : I} {e : E} {a : Fin 4}

omit [Fintype I] in
theorem Blocks.budget [Nonempty V] (h : Blocks g k l) (ho : Outside g l D)
    (hz : ∀ r : Fin 3, (edges k r.succ ∩ Z).card + D.card ≤ 2)
    (hc : SixAcross g k Z) (P : Finset E) :
    2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) P) ≤ (P \ Z).card := by
  have hg := connected_of_four_cuts (h.quartic hc).cuts
  let b (c) := (edges k c ∩ (P \ Z)).card
  have ht (j : Fin 3) : 2 * repairRank g (color (cut k j) true) P ≤ b (j + 1).succ :=
    ho.price h hg (show j + 1 ≠ j by revert j; decide) (hz _) P
  have hs := sum_le_sum (s := univ) fun j _ => ht j
  rw [← mul_sum,show (∑ j : Fin 3, b (j + 1).succ) = ∑ j : Fin 3, b j.succ from
    Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun i => b i.succ)] at hs
  have hw : 2 * (∑ j : Fin 3, repairRank g (color (cut k j) false) P) ≤ b 0 :=
    (hc.shares h).price hg P
  have hb : ∑ c, b c = (P \ Z).card := color_sum k _
  rw [Fin.sum_univ_succ] at hb
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib]
  omega

omit [Fintype I] in
/-- The link test is necessary for these six rows. If the exterior
test holds, it also suffices with all the indicated protected edges. -/
theorem Blocks.budget_iff [Nonempty V] (h : Blocks g k l) (hg : Connected g univ)
    (ho : Outside g l D) (hz : ∀ r : Fin 3, (edges k r.succ ∩ Z).card + D.card ≤ 2) :
    (∀ P : Finset E, 2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) P)
      ≤ (P \ Z).card) ↔ SixAcross g k Z := by
  refine ⟨fun hr f hf => ?_,h.budget ho hz⟩
  refine (monochrome_parts hg f 0 (k := k) ?_).trans (hr _)
  exact fun e he => of_not_not (mt (hf e) (mem_filter.mp he).2)

omit [Fintype I] in
theorem Blocks.walks [Nonempty V] (h : Blocks g k l) (ho : Outside g l D)
    (hz : ∀ r : Fin 3, (edges k r.succ ∩ Z).card + D.card ≤ 2)
    (hc : SixAcross g k Z) : Quartic g ∧ TwelveTurns g Z :=
  ⟨h.quartic hc,twelve_turns (h.quartic hc) h.proper (h.budget ho hz hc)⟩

#print axioms Blocks.budget_iff
#print axioms Blocks.walks

end
end RailBridge.CubicLinks
