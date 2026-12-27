import FactorContacts.EightCost
import FactorContacts.Mixture

/-!
# The mean repair cost at girth eight

The six pairs have one common distribution over all proper colorings.
The charge is one per large part and 83/360 per vertex of a smaller part.
The root needs no charge.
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
    {R : Finset V}

theorem color_rows (hg : Quartic g) (hG : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card) (D : Finset E) :
    240 * (∑ k : Coloring g, rowCount g D k.val) ≤
      Fintype.card (Coloring g) * (720 * largeCount g D + 720 + 166 * (large g D)ᶜ.card) := by
  let L := large g D
  let C (k : Coloring g) v := vertexCost g D k.val L v + 3 * missedFee g D k.val L v
  let S (k : Coloring g) v := vertexSaving g D k.val L v
  have h (k : Coloring g) :
      240 * rowCount g D k.val + (∑ v ∈ Lᶜ, S k v) ≤
        720 * largeCount g D + 720 + ∑ v ∈ Lᶜ, C k v := by
    have hh := extended_rank hg k.property hl h8 D
    have hw := all_row_weights hG hl k.property D
    simp only [C,S,L,sum_add_distrib,← mul_sum]
    omega
  have hu := sum_le_sum (s := univ) fun k _ => h k
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ] at hu
  have hv : ∑ v ∈ Lᶜ, ∑ k : Coloring g, C k v ≤
      ∑ v ∈ Lᶜ, (166 * Fintype.card (Coloring g) + ∑ k : Coloring g, S k v) :=
    sum_le_sum fun v hv => mean_vertex hg hG hl (mem_compl.mp hv) D
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm,
    sum_comm (f := fun v k => S k v)] at hv
  rw [mul_add,mul_left_comm (Fintype.card (Coloring g)) 166,
    ← mul_assoc 166 (Fintype.card (Coloring g)),mul_comm (166 * Fintype.card (Coloring g))]
  unfold L at *
  omega

theorem color_rate [Nonempty (Coloring g)] (hg : Quartic g) (hG : Girth g 8)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (hr : R ∈ (clusters g D univ).parts) :
    ∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ * pairExcess g D (firstPair k.val) ≤
      ∑ A ∈ (clusters g D univ).parts.erase R, partRate (83/360) A := by
  refine le_trans ?_ (rate_erase (by norm_num) hr)
  let f (X : Finset E) := ((clusters g (X ∪ D) univ).parts.card : ℝ)
  have hsum : (∑ k : Coloring g, ∑ i : Duo, f (factor k.val i)) =
      6 * ∑ k : Coloring g, f (firstPair k.val) := by
    rw [sum_comm]
    simp_rw [color_sum g f]
    rw [sum_const,nsmul_eq_mul,card_univ,duo_card]
    norm_num
  have ht : (240:ℝ) * (∑ k : Coloring g, ∑ i : Duo, f (factor k.val i)) ≤
      Fintype.card (Coloring g) * (720 * (largeCount g D : ℝ) + 720 + 166 * (large g D)ᶜ.card) := by
    have h := color_rows hg hG hl h8 D
    unfold f
    unfold rowCount at h
    exact_mod_cast h
  have hc : 0 < (Fintype.card (Coloring g) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [hsum] at ht
  rw [← mul_sum,inv_mul_le_iff₀ hc]
  change (∑ k : Coloring g, (f (firstPair k.val) - 1 + (f (univ \ firstPair k.val) - 1))) ≤ _
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    other_color_sum g f]
  linarith only [ht]

theorem girth_eight_price [Nonempty V] [Nonempty (Coloring g)] (hg : Quartic g)
    (hG : Girth g 8)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card) (D : Finset E) :
    2*(194/509) * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-194/509) * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤
      (1357/8144 - 1357/(8144 * Fintype.card V)) * (univ \ D).card := by
  have h := mixture_rate (D := D) (a := 194/509) (b := 1357/16288) (q := 83/360)
    hg (hG.weaken (by decide)) h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun _ hr => color_rate hg hG (hG.loopless (by decide)) h8 hr)
  exact h.trans_eq (by ring)

#print axioms color_rows
#print axioms girth_eight_price

end
end RailBridge.FactorSwap
