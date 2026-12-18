import SubtourGroups
import TreeSeparator
import ThresholdResidual
import FiveResidues
import SmallCeiling

/-!
# The ceiling of each leaf price

For an integer cost below two, the zero edges impose a bound on the
total split length. Apply this bound with the complementary residues
as radii. The result rules out one full period of radii.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- Radii on the zero edges pay for half the total length of all splits. -/
theorem radius_sum_bound {x : V → V → ℝ} (hx : SubtourFeasible x)
    (f : V → V → ℕ) (hcost : objective (fun i j => (f i j : ℝ)) x < 2)
    (L : Multiset (Finset V)) (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (b : V → ℕ) (hb : ∀ i j, f i j = 0 → lengthSum L i j ≤ b i + b j) :
    L.card ≤ 2 * ∑ i, b i := by
  classical
  by_contra! h
  obtain ⟨J,fj,hJ,A,hne,hd,hfar,hlt⟩ :=
    tree_separator 1 (by decide) (by decide) L b hL (by simpa)
  rw [one_mul] at hlt
  have hcross (i j : J) (hij : i ≠ j) (a : V) (ha : a ∈ A i) (v : V) (hv : v ∈ A j) :
      1 ≤ (f a v : ℝ) := by
    have hp : 0 < f a v := Nat.pos_of_ne_zero fun hz =>
      not_le_of_gt (hfar i j hij a ha v hv) (hb _ _ hz)
    exact_mod_cast Nat.succ_le_iff.mpr hp
  have hp := subtour_group_cost hx hJ A hne hd (fun i j => (f i j : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hcross
  have ht : Fintype.card J + ∑ j, (A j).card < Fintype.card V + 2 := by
    exact_mod_cast hp.trans_lt (add_lt_add_left hcost (Fintype.card V : ℝ))
  omega

omit [Fintype V] [DecidableEq V] in
private theorem charge_lt {k : ℕ} (hk : 0 < k) (q : V → ℕ) (i : V) :
    residueCharge k (q i) < k ∧ (¬ k ∣ q i → 0 < residueCharge k (q i)) := by
  by_cases h : k ∣ q i
  · simp [residueCharge,h,hk]
  have h₀ : q i % k ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr h
  have h₁ := Nat.mod_lt (q i) hk
  simp only [residueCharge,if_neg h]
  omega

private theorem pair_charge_lt {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (hc : 3 ≤ (univ.filter fun v => ¬ k ∣ q v).card)
    (hs : ∑ i, residueCharge k (q i) = k) (i j : V) (hij : i ≠ j) :
    residueCharge k (q i) + residueCharge k (q j) < k := by
  let b (v : V) := residueCharge k (q v)
  have hex : ¬ (univ.filter fun v => ¬ k ∣ q v) ⊆ ({i,j}:Finset V) := by
    intro h
    have ht := card_le_card h
    rw [card_pair hij] at ht
    omega
  obtain ⟨v,hv,hne⟩ := not_subset.mp hex
  have hvpos : 0 < b v := (charge_lt hk q v).2 (mem_filter.mp hv).2
  have hh : (∑ x ∈ insert v {i,j}, b x) ≤ ∑ x, b x := sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert hne,sum_pair hij] at hh
  dsimp only [b] at hh hvpos
  omega

/-- Valid ceiling prices of sum two below the target give an integral residual.
On its zero edges, the two complementary residues cover the split length. -/
theorem ceiling_zero_edges (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (hprice : ∀ i j, q i ⌈/⌉ k + q j ⌈/⌉ k ≤ 2 * armPrice k q (lengthSum L) i j)
    (hsum : (∑ i, q i ⌈/⌉ k) + 2 = (L.card + ∑ i, q i) ⌈/⌉ k) :
    ∃ f : V → V → ℕ, objective (fun i j => (f i j : ℝ)) (used U) < 2 ∧
      ∀ i j, f i j = 0 → lengthSum L i j ≤ residueCharge k (q i) + residueCharge k (q j) := by
  let p (i) := q i ⌈/⌉ k
  let C := armPrice k q (lengthSum L)
  obtain ⟨hpar,hcost,_⟩ := HalfCuts.TripleWeights.price_residual hu hn
    hk q L hL he hbad p hprice hsum
  refine ⟨parityResidual C p,hcost,?_⟩
  intro i j h
  have hpi : p i + p j ≤ 2 * C i j := hprice i j
  have hpar' := hpar i j
  unfold parityResidual at h
  have hzero : 2*C i j = p i + p j := by omega
  have ht := arm_total hk q (lengthSum L) i j (he i j)
  change _ = 2*k*C i j at ht
  have hq (v : V) : k * p v = q v + residueCharge k (q v) := ceiling_product hk
  rw [mul_comm 2 k,mul_assoc,hzero,mul_add,hq,hq] at ht
  omega

/-- If the split count and gap give three periods, three active leaves
need more than one period of complementary residues. -/
theorem ceiling_radii (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (h3 : 3*k + (∑ i, q i) = k * ((L.card + ∑ i, q i) ⌈/⌉ k))
    (hc : 3 ≤ (univ.filter fun v => ¬ k ∣ q v).card) :
    k < ∑ i, residueCharge k (q i) := by
  let b (v : V) := residueCharge k (q v)
  let p (v : V) := q v ⌈/⌉ k
  let M := (L.card + ∑ i, q i) ⌈/⌉ k
  have htotal : k * (∑ i, p i) = (∑ i, q i) + ∑ i, b i := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => ceiling_product hk
  have hpos : 0 < ∑ i, b i := by
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hc)
    exact lt_of_lt_of_le ((charge_lt hk q i).2 (mem_filter.mp hi).2)
      (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i))
  apply lt_of_not_ge
  intro hle
  change (∑ i, b i) ≤ k at hle
  change _ = k * M at h3
  have hsum : (∑ i, p i) + 2 = M := by
    apply le_antisymm
    · apply Nat.le_of_mul_le_mul_left _ hk
      rw [mul_add,htotal]
      omega
    have hh : M < (∑ i, p i) + 3 := by
      apply Nat.lt_of_mul_lt_mul_left (a := k)
      rw [mul_add,htotal]
      omega
    omega
  have hb : (∑ i, b i) = k := by
    rw [← hsum,mul_add,htotal] at h3
    omega
  have hprice := ceiling_pair_valid hk q L he (pair_charge_lt hk q hc hb)
  obtain ⟨f,hcost,hz⟩ := ceiling_zero_edges hu hn hk q L hL he hbad hprice hsum
  have hcount := radius_sum_bound hu.feasible f hcost L hL b hz
  have hm : M ≤ (∑ i, p i) + 1 := by
    apply (ceilDiv_le_iff_le_mul hk).mpr
    rw [mul_add,htotal,mul_one]
    omega
  omega

#print axioms radius_sum_bound
#print axioms ceiling_radii
end
end HalfCuts
