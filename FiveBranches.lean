import FourTerminals
import NodeBudget
import StrictGap

/-!
# The last three residue patterns at denominator five

The sum of the internal length and the count of nonzero remainders is below fourteen.
Each remaining pattern requires fourteen units or more.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- A tree with gap four at denominator five cannot give a strict violation
when its length and leaf remainders exceed five periods. -/
theorem five_branch (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hd : ∀ i j, lengthSum L i j < L.card) (hsize : 3 ≤ L.card)
    (hgap : 5 * ((L.card + ∑ i, q i) ⌈/⌉ 5) - (L.card + ∑ i, q i) = 4)
    (hmass : 26 ≤ L.card + fiveResidueMass q)
    (hbad : objective (fun i j => (armPrice 5 q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ 5 : ℕ) : ℝ)) : False := by
  have hs (S : Finset V) (hS : S ∈ L) := (hm _ hS).1
  have hf : (terminalSides L).card ≤ 3 := by
    by_contra! hf
    obtain ⟨D,hD⟩ := card_pos.mp (by omega : 0 < (terminalSides L).card)
    have hrest : 2 < ((terminalSides L).erase D).card := by
      rw [card_erase_of_mem hD]
      omega
    obtain ⟨A,hA,B,hB,C,hC,hAB,hAC,hBC⟩ := two_lt_card.mp hrest
    obtain ⟨hAD,hAt⟩ := mem_erase.mp hA
    obtain ⟨hBD,hBt⟩ := mem_erase.mp hB
    obtain ⟨hCD,hCt⟩ := mem_erase.mp hC
    have ha := mem_terminalSides.mp hAt
    have hb := mem_terminalSides.mp hBt
    have hc := mem_terminalSides.mp hCt
    have hd' := mem_terminalSides.mp hD
    have disj {X Y} (hx : terminalSide L X) (hy : terminalSide L Y) (hne : X ≠ Y) :=
      splitCells_disjoint (terminalSide_mem_splitCells hx) (terminalSide_mem_splitCells hy) hne
    exact no_four_terminals hu hn r L q hm he hbad hgap hmass A B C D
      (splitSide_large hs ha.1) (splitSide_large hs hb.1)
      (splitSide_large hs hc.1) (splitSide_large hs hd'.1)
      (disj ha hb hAB) (disj ha hc hAC) (disj ha hd' hAD) (disj hb hc hBC)
      (disj hb hd' hBD) (disj hc hd' hCD)
      (splitSide_mem_or_compl_mem ha.1) (splitSide_mem_or_compl_mem hb.1)
      (splitSide_mem_or_compl_mem hc.1) (splitSide_mem_or_compl_mem hd'.1)
      ha.2.2 hb.2.2 hc.2.2 hd'.2.2
  have hupp := terminal_charges hu (by decide : 0 < 5) q hm hl (by omega) he
  have htips : ((terminalSides L).card : ℝ) ≤ 3 := by exact_mod_cast hf
  have hbud := triangle_budget hu (by decide : 0 < 5) q L he hbad
  rw [hgap] at hbud
  norm_num at hbud
  have htop : fiveResidueCount q + L.card < 14 := by
    change ((fiveResidueCount q : ℕ) : ℝ) ≤ _ at hupp
    have h : (fiveResidueCount q : ℝ) + L.card < 14 := by linarith
    exact_mod_cast h
  obtain ⟨A,B,C,P,ha,hb,hc,hab,hac,hbc,hp,ht,_,hsz,hD⟩ :=
    terminal_splits r L hm hl hd hsize
  have hD' (i j : V) : lengthSum L i j =
      across B i j + across C i j + across A i j + lengthSum P i j := by rw [hD]; omega
  have hD'' (i j : V) : lengthSum L i j =
      across C i j + across A i j + across B i j + lengthSum P i j := by rw [hD]; omega
  have hA := end_region hab hac (fun S h => (ht S h).1) hD
  have hB := end_region hbc hab.symm (fun S h => (ht S h).2.1) hD'
  have hC := end_region hac.symm hbc.symm (fun S h => (ht S h).2.2) hD''
  have hbound := endpoint_threshold_bound hu hn q L (fun S hS => (hs S hS).proper) he hbad hgap
  have hcases := five_residue_patterns_of_violation hu q L he hbad hgap
    ha hb hc hab hac hbc hp hsz hD hA hB hC hmass hbound
  omega

#print axioms five_branch
end
end HalfCuts
