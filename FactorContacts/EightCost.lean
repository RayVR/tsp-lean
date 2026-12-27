import FactorContacts.MeanWeights
import FactorContacts.AllCuts
import FactorContacts.ZeroContacts

/-!
# The local allowance at girth eight

Only vertices with p + h at most one need a mean over colorings.
For the others, a bound of ten units per missed row suffices.
Here p counts contacts and h counts edges to the vertices
that have at least two contacts.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}
    {w : V}

def conditional (p h a : ℕ) := if p + h ≤ 1 then a else 0

private theorem charge_zero {z h d a F : ℕ} (hF : F ≤ 10 * z) (ha : F + 36 ≤ a + 6*z)
    (hz : 2*z + 2*h + d ≤ 12) :
    cost8 0 h d z + 3*F + 3*conditional 0 h 54 ≤
      166 + 3*conditional 0 h a := by
  norm_num [cost8,upperCost,sideCost,lowCost,conditional]
  split <;> omega

private theorem charge_one {z h r d a F : ℕ} (hF : F ≤ 10 * z) (ha : F + 18 ≤ a + 6*z)
    (hz : 2*z + 2*h ≤ 6+r) (hr : r ≤ h) (hh : h ≤ 3) :
    cost8 1 h d z + 3*F + 3*conditional 1 h 27 ≤
      166 + saving8 1 h r z + 3*conditional 1 h a := by
  norm_num [cost8,upperCost,sideCost,lowCost,saving8,linkSaving,conditional]
  split_ifs <;> omega

private theorem charge_high {p z h r d a F : ℕ} (hF : F ≤ 10 * z) (hp : 2 ≤ p)
    (hc : p ≤ 4) (hz : z ≤ (4 - p).choose 2) :
    cost8 p h d z + 3*F + 3*conditional p h (27*(2-p)) ≤
      166 + saving8 p h r z + 3*conditional p h a := by
  have ht : ¬p + h ≤ 1 := by omega
  rw [conditional,if_neg ht,conditional,if_neg ht]
  interval_cases p <;>
    norm_num [cost8,upperCost,sideCost,lowCost,saving8,linkSaving,Nat.choose] at hz ⊢ <;> omega

private theorem charge_vertex (hg : Quartic g) (hp : Proper g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hv : v ∉ L) (D : Finset E) :
    let p := (portsTo g L v).card
    let h := (portsTo g (near g L 2) v).card
    vertexCost g D k L v + 3 * missedFee g D k L v + 3*conditional p h (27*(2-p)) ≤
      166 + vertexSaving g D k L v + 3*conditional p h (availableFee g k L v) := by
  dsimp only [vertexCost,vertexSaving]
  have hF := missed_max g D k L v
  have ha := missed_min hp hv D
  by_cases h0 : (portsTo g L v).card = 0
  · rw [h0] at ha ⊢
    have hu := charge_zero hF ha (no_missed hg hp hl (in_none.mpr ⟨hv,h0⟩) D)
    exact hu.trans (by omega)
  by_cases h1 : (portsTo g L v).card = 1
  · rw [h1] at ha ⊢
    have hn : v ∉ reach g L 2 := outside_reach.mpr ⟨hv,by omega⟩
    have hu := ports_together hg hn
    have hm := low_missed hg hp hn D
    simp only [h1,if_true] at hm
    exact charge_one hF ha (by omega) (card_le_card (filter_subset _ _)) (by omega)
  exact charge_high hF (by omega) (ports_le hg _ _) (missed_le hp hv)

private theorem conditional_sum (hG : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (L : Finset V) (v : V) :
    let p := (portsTo g L v).card
    let h := (portsTo g (near g L 2) v).card
    ∑ k : Coloring g, conditional p h (availableFee g k.val L v) ≤
      ∑ _k : Coloring g, conditional p h (27*(2-p)) := by
  dsimp only
  rw [sum_const,smul_eq_mul,card_univ]
  by_cases ht : (portsTo g L v).card + (portsTo g (near g L 2) v).card ≤ 1
  · simp only [conditional,if_pos ht]
    by_cases h : (portsTo g L v).card = 0
    · rw [h,mul_comm]
      exact no_average hG hl h
    have h1 : (portsTo g L v).card = 1 := by omega
    rw [h1,mul_comm]
    exact one_average hG hl h1
  simp [conditional,ht]

theorem mean_vertex (hg : Quartic g) (hG : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hv : v ∉ L) (D : Finset E) :
    ∑ k : Coloring g, (vertexCost g D k.val L v + 3 * missedFee g D k.val L v) ≤
      166 * Fintype.card (Coloring g) + ∑ k : Coloring g, vertexSaving g D k.val L v := by
  have hu := sum_le_sum (s := univ) fun (k : Coloring g) _ => charge_vertex hg k.property hl hv D
  rw [sum_add_distrib,sum_add_distrib (f := fun k : Coloring g => 166 + vertexSaving g D k.val L v),
    sum_add_distrib (f := fun _ => 166),sum_const (b := 166),smul_eq_mul,card_univ,← mul_sum,
    ← mul_sum] at hu
  have ht := conditional_sum hG hl L v
  omega

#print axioms mean_vertex

end
end RailBridge.FactorSwap
