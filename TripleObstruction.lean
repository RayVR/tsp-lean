import ContractPrices
import NeutralCell
import TripleResidue
import ShrinkTriples
import ToughDenominators

/-!
# A finite obstruction for each fixed denominator

If a symmetric triple projection violates a cut with denominator k,
a violation occurs on n vertices with n < 18(k − 1).
The proof removes one vertex from a neutral cell at each step.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

theorem smaller_violation (hu : TripleWeights U)
    {k : ℕ} (hk : 2 ≤ k) (hn : 18 * (k-1) ≤ Fintype.card V)
    (hbad : ¬ Denominator k (used U)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : W → W → W → ℝ),
      Fintype.card W + 1 = Fintype.card V ∧ TripleWeights T ∧ ¬ Denominator k (used T) := by
  classical
  have hk' : 0 < k := by omega
  have hn' : 3 ≤ Fintype.card V := by omega
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  rw [canonical_iff hu.feasible hn' hk' r] at hbad
  push_neg at hbad
  obtain ⟨M,hm,_,he,hmul,_,hbad⟩ := hbad
  let L := M.filter large
  let q := fun a => M.count (leaf r a)
  have hl : L.card < 3 * (k-1) := triple_short_tree hu hk' M
    (fun A hA => ⟨(hm A hA).1,fun e => (hm A hA).2 (e.symm ▸ mem_univ _)⟩)
    he (not_le_of_gt hbad)
  have hlen (a b : V) (hab : a ≠ b) : lengthSum M a b = lengthSum L a b + q a + q b :=
    leaf_lengths hn' r M hm a b hab
  have hp (a b : V) : Even (lengthSum L a b + q a + q b) := by
    by_cases hab : a = b
    · subst b
      simp [lengthSum,across]
    rw [← hlen a b hab]
    exact he a b
  rw [tree_arms hu.feasible M k q (lengthSum L) hlen,leaf_count hn' r M hm] at hbad
  obtain ⟨S,v,hv,hS,hMass,hq,hcell⟩ := neutral_cell hu hk' (by omega) hn L hl q
    (fun a => hmul _) hp hbad
  obtain ⟨W,fw,dw,g,T,ht,hs,hcount,hpay⟩ := shrink_triples hu S hS hMass.le
  have hw : Fintype.card W + 1 = Fintype.card V := by
    simpa using (hcount (fun _ => 1)).symm
  refine ⟨W,fw,dw,T,hw,ht,fun hr => (not_le.mpr hbad) ?_⟩
  let e := fun i : Option {w // w ∉ S} => i.elim v Subtype.val
  have hid (a : V) : q (e (cellLabel S a)) = q a ∧
      lengthSum L (e (cellLabel S a)) a = 0 := by
    by_cases ha : a ∈ S
    · rw [(cellLabel_none _ _).mpr ha]
      exact hcell a ha
    · rw [(cellLabel_some S a ⟨a,ha⟩).mpr rfl]
      simp [e,lengthSum,across]
  exact contract_prices ht (by omega) hcount hpay hs hk' L
    (fun _ hA => (Multiset.mem_filter.mp hA).2.proper) q hp e
    (fun a => (hid a).2) (fun a => (hid a).1) hq hr

theorem small_violation (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 2 ≤ k) (hbad : ¬ Denominator k (used U)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : W → W → W → ℝ),
      3 ≤ Fintype.card W ∧ Fintype.card W < 18 * (k-1) ∧
      TripleWeights T ∧ ¬ Denominator k (used T) := by
  generalize h : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hsmall : Fintype.card V < 18 * (k-1)
    · exact ⟨V,inferInstance,inferInstance,U,hn,hsmall,hu,hbad⟩
    obtain ⟨W,_,_,T,hw,ht,hfail⟩ := smaller_violation hu hk (le_of_not_gt hsmall) hbad
    exact ih (Fintype.card W) (by omega) ht (by omega) hfail rfl

/-- One small witness has a residue bound and a one-tough graph on edges with zero error. -/
theorem bounded_witness (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 2 ≤ k) (hbad : ¬ Denominator k (used U)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : W → W → W → ℝ)
      (r : W) (M : Multiset (Finset W)),
      3 ≤ Fintype.card W ∧ Fintype.card W < 18 * (k-1) ∧ TripleWeights T ∧
      (∀ S ∈ M, S.Nonempty ∧ r ∉ S) ∧
      (∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      (∀ a b, Even (lengthSum M a b)) ∧ (∀ A, M.count A < 2 * k) ∧
      (∀ A, large A → M.count A < k) ∧
      (∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ A : J → Finset W,
        (∀ i, (A i).Nonempty) →
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
        (∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, k ∣ halfDist M a b → used T a b = 0) →
        Fintype.card J + ∑ i, (A i).card ≤ Fintype.card W) ∧
      (∑ a, residue k (M.count (leaf r a))) < 4 * (k * (M.card ⌈/⌉ k) - M.card) ∧
      objective (treePrice M k) (used T) < ((M.card ⌈/⌉ k : ℕ) : ℝ) := by
  classical
  have hk' : 0 < k := by omega
  obtain ⟨W,fw,dw,T,hw,hsize,ht,hfail⟩ := small_violation hu hn hk hbad
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  rw [denominator_iff_tough ht.feasible hw hk' r] at hfail
  push_neg at hfail
  obtain ⟨M,hm,hc,he,hmul,hl,htough,hfail⟩ := hfail
  refine ⟨W,fw,dw,T,r,M,hw,hsize,ht,hm,hc,he,hmul,hl,htough,?_,hfail⟩
  have hc := residue_bound ht hw hk' r M hm he
  have hs := hc.trans_lt (mul_lt_mul_of_pos_left hfail (by positivity))
  norm_cast at hs
  rw [mul_assoc] at hs
  have : M.card ≤ k * (M.card ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk').mp le_rfl
  omega

#print axioms bounded_witness
#print axioms smaller_violation
#print axioms small_violation
end
end HalfCuts
