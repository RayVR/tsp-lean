import BranchObstruction

/-!
# Necessary conditions on all internal cuts

A finite witness must have branches. The diameter, the number of cuts
and the minimum residue of a parity correction have bounds in terms
of the same integer gap.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- A violation for a triple projection requires a tree with these properties. -/
theorem reduced_obstruction (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 2 ≤ k) (hf : ¬ Denominator k (used U)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (T : W → W → W → ℝ) (r : W) (L : Multiset (Finset W)) (q : W → ℕ) (g : ℕ),
      3 ≤ Fintype.card W ∧ Fintype.card W < 18 * (k-1) ∧ TripleWeights T ∧
      (∀ S ∈ L, large S ∧ r ∉ S) ∧
      (∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      (∀ a b, Even (lengthSum L a b + q a + q b)) ∧
      (∀ S, L.count S < k) ∧ (∀ a, q a < 2*k) ∧
      (2 ≤ g ∧ g < k ∧ L.card + (∑ v, q v) + g =
        k * ((L.card + ∑ v, q v) ⌈/⌉ k)) ∧
      (3 ≤ L.toFinset.card ∧ L.card < 3 * g) ∧
      (∀ a b, lengthSum L a b + k ≤ L.card + g) ∧
      (∑ a, residue k (q a)) < 4 * g ∧
      (∀ D : Finset W, Even (Fintype.card W + D.card) →
        (∀ S ∈ L, Odd (S.card + (D ∩ S).card)) →
        ∀ B ⊆ D, D.card ≤ B.card + 2 → k ≤ g + ∑ v ∈ B, residue k (q v)) ∧
      objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) (used T) <
        (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ) := by
  classical
  have hp : 0 < k := by omega
  obtain ⟨W,fw,dw,T,r,M,hw,hsize,ht,hm,hc,he,hmul,hml,hres,hfail⟩ :=
    bounded_witness hu hn hk hf
  let L := M.filter large
  let q := fun a => M.count (leaf r a)
  let N := L.card + ∑ v, q v
  let g := k * (N ⌈/⌉ k) - N
  have hcount : M.card = N := leaf_count hw r M hm
  have hsub : L ≤ M := Multiset.filter_le _ _
  have hL (S : Finset W) (hS : S ∈ L) : large S ∧ r ∉ S :=
    ⟨(Multiset.mem_filter.mp hS).2,(hm S (Multiset.mem_of_le hsub hS)).2⟩
  have hcL (A : Finset W) (hA : A ∈ L) (B : Finset W) (hB : B ∈ L) :=
    hc A (Multiset.mem_of_le hsub hA) B (Multiset.mem_of_le hsub hB)
  have hlen (a b : W) (hab : a ≠ b) : lengthSum M a b = lengthSum L a b + q a + q b :=
    leaf_lengths hw r M hm a b hab
  have heL (a b : W) : Even (lengthSum L a b + q a + q b) := by
    by_cases hab : a = b
    · subst b
      simp [lengthSum,across]
    rw [← hlen a b hab]
    exact he a b
  have hbad := hfail
  rw [tree_arms ht.feasible M k q (lengthSum L) hlen,hcount] at hbad
  obtain ⟨hthree,hdiam,hcopies⟩ := branch_obstruction ht.feasible hp r L q
    (fun S hs => hm S (Multiset.mem_of_le hsub hs)) hcL heL hbad
  have hN : N ≤ k * (N ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hp).mp le_rfl
  have hgap : g < k := by
    unfold g
    rw [Nat.ceilDiv_eq_add_pred_div]
    have := Nat.mul_div_le (N+k-1) k
    omega
  have hshort : L.card < 3 * g := by
    have hl := (short_tree ht.feasible (fun S hS => ht.cut_slack S hS) hp M
      (fun S hS => ⟨(hm S hS).1,fun e => (hm S hS).2 (e.symm ▸ mem_univ _)⟩)
      he (not_le.mpr hfail)).1
    rw [hcount] at hl
    change (1:ℝ) / 3 * (L.card : ℝ) < g at hl
    have hr : (L.card : ℝ) < 3 * (g : ℝ) := by linarith
    exact_mod_cast hr
  have htwo : 2 ≤ g := by have := L.toFinset_card_le; omega
  refine ⟨W,fw,dw,T,r,L,q,g,hw,hsize,ht,hL,hcL,heL,?_,fun a => hmul _,
    ⟨htwo,hgap,Nat.add_sub_of_le hN⟩,⟨hthree,hshort⟩,hdiam,?_,hcopies,hbad⟩
  · intro S
    unfold L
    rw [Multiset.count_filter]
    split
    · exact hml _ (by assumption)
    exact hp
  rw [hcount] at hres
  exact hres

#print axioms reduced_obstruction
end
end HalfCuts
