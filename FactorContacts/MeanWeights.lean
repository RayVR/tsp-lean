import FactorContacts.ExchangeWeights
import FactorContacts.Rows

/-!
# The mean weight of all pairs that avoid a contact

At a vertex with no contacts, all six pairs have total mean weight at most 54.
At a vertex with one contact, the three remaining pairs have total mean weight at most 27.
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

def available (g : E → V × V) (k : E → Fin 4) (L : Finset V) (v : V) :=
  univ.filter fun i : Duo => Disjoint i.val (contact g L k v)

def availableFee (g : E → V × V) (k : E → Fin 4) (L : Finset V) (v : V) :=
  ∑ i ∈ available g k L v, cycleFee g v (factor k i)

def missedFee (g : E → V × V) (D : Finset E) (k : E → Fin 4) (L : Finset V) (v : V) :=
  ∑ i ∈ missed g D k L v, cycleFee g v (factor k i)

theorem missed_max (g : E → V × V) (D : Finset E) (k : E → Fin 4) (L : Finset V) (v : V) :
    missedFee g D k L v ≤ 10 * (missed g D k L v).card := by
  have h := sum_le_sum (s := missed g D k L v) fun i _ => (fee_range g v (factor k i)).2
  rw [sum_const,smul_eq_mul,mul_comm] at h
  exact h

theorem missed_min (hp : Proper g k) (hv : v ∉ L) (D : Finset E) :
    missedFee g D k L v + 6 * (4 - (portsTo g L v).card).choose 2 ≤
      availableFee g k L v + 6 * (missed g D k L v).card := by
  let I := missed g D k L v
  let J := available g k L v
  have hs : I ⊆ J := fun _ h => mem_filter.mpr ⟨mem_univ _,missed_avoids hv h⟩
  have hh : J.card = (4 - (portsTo g L v).card).choose 2 := by
    rw [← contact_size hp,← omit_colors]; rfl
  have hu := sum_le_sum (s := J \ I) fun i _ => (fee_range g v (factor k i)).1
  rw [sum_const,smul_eq_mul] at hu
  have ht : (∑ i ∈ J \ I, cycleFee g v (factor k i)) + missedFee g D k L v =
      availableFee g k L v := sum_sdiff hs
  have := card_sdiff_add_card_eq_card hs
  change _ ≤ _ + 6 * I.card
  omega

theorem no_average (hg : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : (portsTo g L v).card = 0) :
    ∑ k : Coloring g, availableFee g k.val L v ≤ 54 * Fintype.card (Coloring g) := by
  have he (k : Coloring g) : available g k.val L v = univ := by
    simp [available,contact,card_eq_zero.mp hp]
  simp only [availableFee,he]
  rw [sum_comm]
  simp_rw [color_sum g (cycleFee g v)]
  rw [sum_const,smul_eq_mul,card_univ,duo_card]
  have := full_fee hg hl v
  omega

theorem one_average (hg : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : (portsTo g L v).card = 1) :
    ∑ k : Coloring g, availableFee g k.val L v ≤ 27 * Fintype.card (Coloring g) := by
  obtain ⟨e,he⟩ := card_eq_one.mp hp
  let f (X : Finset E) := if e ∉ X then cycleFee g v X else 0
  let q (X : Finset E) : ℕ := if e ∉ X then 9 else 0
  have h (i : Duo) : ∑ k : Coloring g, f (factor k.val i) ≤
      ∑ k : Coloring g, q (factor k.val i) := by
    rw [color_sum g f,color_sum g q]
    exact omitted_fee hg hl v e
  have hu := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_comm,sum_comm (f := fun (i : Duo) (k : Coloring g) => q (factor k.val i))] at hu
  have hx (k : Coloring g) : availableFee g k.val L v = ∑ i, f (factor k.val i) := by
    simp [availableFee,available,contact,he,f,sum_filter]
  have hq (k : Coloring g) : ∑ i, q (factor k.val i) = 27 := by
    simp only [q,mem_factor]
    rw [← sum_filter,sum_const,smul_eq_mul,omit_one]
  simp_rw [hx]
  simp_rw [hq] at hu
  rw [sum_const,smul_eq_mul,card_univ,mul_comm] at hu
  exact hu

theorem weighted_cover (hg : Girth g 8) (hx : Two g X) (he : EvenParts g X)
    (ha : A.Nonempty) (hc : Closed g X A) :
    80 ≤ ∑ v ∈ A, cycleFee g v X := by
  have hh (v) (hv : v ∈ A) :
      (if A.card ≤ 8 then 10 else if 14 ≤ A.card then 6 else 8) ≤ cycleFee g v X := by
    have := card_le_card (hc.contains hv)
    unfold cycleFee
    dsimp only
    split_ifs <;> omega
  have hu := sum_le_sum hh
  rw [sum_const,smul_eq_mul] at hu
  obtain ⟨t,ht⟩ := hc.even he
  have := hg.lower hx ha hc
  refine le_trans ?_ hu
  split_ifs <;> omega

theorem all_row_weights (hg : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k)
    (D : Finset E) :
    80 * rowCount g D k ≤ 80 * metCount g D k + ∑ v ∈ (large g D)ᶜ,
      missedFee g D k (large g D) v :=
  weighted_rows g D k (fun i v => cycleFee g v (factor k i))
    (fun i _ => weighted_cover hg (factor_two hl hp i) (factor_even hp i))

#print axioms one_average
#print axioms all_row_weights

end
end RailBridge.FactorSwap
