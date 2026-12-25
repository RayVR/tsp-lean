import TriangleArmCuts
import RailPortCuts

/-!
# A marginal test for triangle expansions

Use one pattern per row. The lengths of the rails can differ.
Each step needs s omissions. At an end, each inactive triangle already
requires an omission of the corresponding arm.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

variable {I : Type} [DecidableEq I]
  {L : I → ℕ} {R : Equiv.Perm (I × Bool)} {m : ℕ}

/-- All counts are over the same list of patterns.
The two maxima include the compulsory gaps at inactive ends. -/
def TriangleArmLaw (L : I → ℕ) (R : Equiv.Perm (I × Bool)) (m budget : ℕ) : Prop :=
  ∃ (D : Fin m → Finset I) (A : Fin m → Finset (I × Bool)) (F : Fin m → Finset I),
    (∀ j, TrianglePattern R (D j) (A j) (F j)) ∧
    ∀ i,
      let d := (univ.filter fun j => i ∈ D j).card
      let f := (univ.filter fun j => i ∈ F j).card
      let p := fun b => (univ.filter fun j => (i,b) ∉ A j).card
      ∃ s, m + d ≤ budget + 2 * s ∧ L i * s + max s (p false) + max s (p true) + f ≤ d

private theorem even_charge (a : Fin m → ℕ) (D : Fin m → Finset I) (i : I)
    (hd : ∀ j, i ∈ D j ↔ Even (a j)) :
    m + (univ.filter fun j => i ∈ D j).card ≤
      ∑ j, if a j = 0 then 2 else a j := by
  have h (j) : 1 + (if i ∈ D j then 1 else 0) ≤ if a j = 0 then 2 else a j := by
    simp only [hd, Nat.even_iff]
    split_ifs <;> omega
  simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, ← card_filter] using sum_le_sum (s := univ) fun j _ => h j

variable [Fintype I]

/-- The full metric test can count a gap in the interior or on either arm.
The allowed number of gaps depends on the even rails with no gap. -/
theorem triangle_arm_law_of_packing {q : ℕ} (hL : ∀ i, 1 ≤ L i)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    {r : VarCity L} {x : VarCity L → VarCity L → ℝ} (hx : SubtourFeasible x)
    (hv : VarValue r R x) (hw : WalkPacking x m (2 * q)) :
    TriangleArmLaw L R m (2 * q) := by
  obtain ⟨a, b, hrail, hcap, he, hc⟩ := port_counts_of_packing hL hR hx hv hw
  let z := fun j p => b j p + b j (R.symm p)
  have patterns := fun j => pattern_of_arm_counts hR htri (a j) (b j) (he j) (hc j)
  dsimp only at patterns
  choose D A F h using patterns
  refine ⟨D, A, F, fun j => (h j).1, ?_⟩
  intro i d f p
  obtain ⟨t, ht, ha⟩ := hrail i
  have hbase : m + d ≤ 2 * q + 2 * t :=
    (even_charge (fun j => a j i) D i (fun j => (h j).2.1 i)).trans ha
  let zero := fun u => (univ.filter fun j => z j (i,u) = 0).card
  have hcarm (u) : m + d ≤ 2 * q + 2 * zero u := by
    have hh (j) : i ∈ D j ↔ Even (z j (i,u)) := by
      have e := he j (i,u)
      rw [Nat.add_assoc, Nat.even_add] at e
      exact ((h j).2.1 i).trans e
    have hbound : (∑ j, z j (i,u)) ≤ 2 * q := by
      simp only [z, sum_add_distrib, two_mul]
      exact add_le_add (hcap _) (hcap _)
    apply (even_charge (fun j => z j (i,u)) D i hh).trans
    apply le_trans _ (Nat.add_le_add_right hbound _)
    unfold zero
    rw [card_filter, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by split_ifs <;> omega
  have hp (u) : p u ≤ zero u := by
    apply card_le_card
    exact monotone_filter_right _ fun j => (h j).2.2.1 (i,u)
  have hn : (univ.filter fun j => a j i = 0).card + zero false + zero true + f ≤ d := by
    simp only [zero, f, d, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun j _ => (h j).2.2.2 i
  let s := min t (min (zero false) (zero true))
  refine ⟨s, ?_, ?_⟩
  · have := hcarm false
    have := hcarm true
    unfold s
    omega
  have hstep := (Nat.mul_le_mul_left (L i) (min_le_left t (min (zero false)
    (zero true)))).trans ht
  have h0 := hp false
  have h1 := hp true
  unfold s
  omega

#print axioms triangle_arm_law_of_packing

end RailBridge.Subdivision
