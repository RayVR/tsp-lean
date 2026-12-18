import CeilingRadii
import Sixths

/-!
# The cuts of denominator seven

Descent leaves fifteen to seventeen internal splits.
At fifteen, the complementary residues cannot total one period.
At each of the three lengths, four terminal shores cost too much.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- Each triple projection satisfies all cuts of denominator seven. -/
theorem sevenths (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) :
    Denominator 7 (used U) := by
  by_contra hf
  obtain ⟨W,fw,dw,T,r,L,q,g,hw,_,ht,hm,hl,he,_,_,⟨_,hg,hgap⟩,
    ⟨⟨hratio,_,hdesc⟩,_⟩,_,hrem,⟨_,hm3⟩,_,_,_,_,hbad⟩ :=
    reduced_obstruction hu hn (by decide : 2 ≤ 7) hf
  have hsplit := hdesc (sixths ht hw)
  have hg6 : g = 6 := by omega
  subst g
  let X := (univ.filter fun i => ¬ 7 ∣ q i).card
  let H := ∑ i, q i % 7
  let ρ := ∑ i, residueCharge 7 (q i)
  have hpartition : ρ + H = 7 * X := residue_partition (by decide) q
  have hmass : H ≤ 6 * X := residue_mass_le (by decide : 0 < 7) q
  have hmod : H % 7 = (∑ i, q i) % 7 := (sum_nat_mod univ 7 q).symm
  change 5 * 7 < L.card + H at hrem
  have hX : 4 ≤ X := by omega
  have hcharge : L.card - 8 ≤ ρ := by omega
  have hextra (h : L.card = 15) : 14 ≤ ρ := by
    have hx : 7 < ρ := ceiling_radii ht hw (by decide : 0 < 7) q L
      (fun S hS => (hm _ hS).1.proper) he hbad (by omega) (by exact le_trans (by decide) hX)
    omega
  have hbudget := triangle_budget ht (by decide : 0 < 7) q L he hbad
  have hgap' : 7 * ((L.card + ∑ i, q i) ⌈/⌉ 7) - (L.card + ∑ i, q i) = 6 := by omega
  rw [hgap'] at hbudget
  norm_num at hbudget
  have htips : (terminalSides L).card ≤ 3 := by
    by_contra! hfour
    obtain ⟨ha,hb⟩ := four_terminal_budget ht (by decide : 2 ≤ 7) r q L hm he hfour
    change _ → 3*(ρ:ℝ) + _ ≤ _ at ha hb
    by_cases h : L.card = 15
    · have hc : (14:ℝ) ≤ ρ := by exact_mod_cast hextra h
      norm_num [h] at ha hbudget
      linarith only [hc,hbudget,ha (by linarith)]
    have h16 : (16:ℝ) ≤ L.card := by exact_mod_cast (show 16 ≤ L.card by omega)
    have hc : (8:ℝ) ≤ ρ := by exact_mod_cast (show 8 ≤ ρ by omega)
    norm_num at hb
    linarith only [h16,hc,hbudget,hb (by linarith)]
  have hc := terminal_charges ht (by decide : 0 < 7) q hm hl (by omega) he
  change (X:ℝ) ≤ _ at hc
  have h20 : 20 ≤ L.card + X := by
    by_cases h : L.card = 15
    · have := hextra h
      omega
    omega
  have hx : (20:ℝ) ≤ (L.card:ℝ) + X := by exact_mod_cast h20
  have ht3 : ((terminalSides L).card:ℝ) ≤ 3 := by exact_mod_cast htips
  linarith only [hx,ht3,hc,hbudget]

#print axioms sevenths
end
end HalfCuts
