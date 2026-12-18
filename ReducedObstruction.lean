import GapRatio
import ShortBranches
import CeilingProfile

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
      (4 ≤ g ∧ g < k ∧ L.card + (∑ v, q v) + g =
        k * ((L.card + ∑ v, q v) ⌈/⌉ k)) ∧
      ((3 * k + 3 ≤ 4 * g ∧ 18*k < 5*L.card + 9*g ∧
        (Denominator (k-1) (used T) → 3*k ≤ L.card + g)) ∧ 2 * k ≤ L.card + g) ∧
      (Even k → L.card + (∑ v, q v % 2) < 3 * g) ∧
      5 * k < L.card + ∑ v, q v % k ∧
      (3 ≤ L.toFinset.card ∧ L.card + 2 ≤ 3 * g ∧
        (L.card + 2 = 3*g → 3*k + 5 ≤ 4*g) ∧
        ((∀ i j, q i ⌈/⌉ k + q j ⌈/⌉ k ≤ 2 * armPrice k q (lengthSum L) i j) →
          (∑ i, q i ⌈/⌉ k) + 2 = (L.card + ∑ i, q i) ⌈/⌉ k →
          4*k < L.card + 2*g ∧ L.card + 3 ≤ 3*g ∧ 4*k + 4 ≤ 5*g)) ∧
      (∀ a b, lengthSum L a b + k ≤ L.card + g) ∧
      (∑ a, residue k (q a)) < 4 * g ∧
      (∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ A : J → Finset W,
        (∀ i, (A i).Nonempty) →
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
        (∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, 2 * k ∣ lengthSum L a b + q a + q b → used T a b = 0) →
        Fintype.card J + ∑ i, (A i).card ≤ Fintype.card W) ∧
      (∀ D : Finset W, Even (Fintype.card W + D.card) →
        (∀ S ∈ L, Odd (S.card + (D ∩ S).card)) →
        ∀ B ⊆ D, D.card ≤ B.card + 2 → k ≤ g + ∑ v ∈ B, residue k (q v)) ∧
      objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) (used T) <
        (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ) := by
  classical
  have hp : 0 < k := by omega
  obtain ⟨W,fw,dw,T,r,M,hw,hsize,ht,hm,hc,he,hmul,hml,htough,hres,hfail⟩ :=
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
  obtain ⟨hmin,_,htwo,hshort,hgap⟩ := strict_gap ht hw hp r L q hL hcL heL hbad
  obtain ⟨_,hprice,_,hdesc⟩ := split_gap_ratio ht hw hp r L q hL hcL heL hbad
  have hsplit : 18*k < 5*L.card + 9*g := by
    have hnonneg := totalSpare_nonneg ht L (fun S hS => (hL S hS).1)
    change _ < 5*(L.card:ℝ) + 9*(g:ℝ) at hprice
    have hc : 18*(k:ℝ) < 5*L.card + 9*(g:ℝ) := by linarith only [hprice,hnonneg]
    exact_mod_cast hc
  have heven (hev : Even k) : L.card + (∑ v, q v % 2) < 3 * g := by
    have ho := odd_budget ht hp hev r q L hcL (fun S hs => (hL S hs).2) heL
      (fun S hs => (hL S hs).1)
    have hb := triangle_budget ht hp q L heL hbad
    change _ + _ + (L.card : ℝ) < 3 * (g : ℝ) at hb
    have hh : (L.card : ℝ) + leafOddMass q < 3 * (g : ℝ) := by linarith
    unfold leafOddMass at hh
    exact_mod_cast hh
  have hrem : 5 * k < L.card + ∑ v, q v % k := by
    by_contra! hsmall
    exact (not_lt.mpr (five_periods ht hw hp L q
      (fun S hs => (hL S hs).1.proper) heL hsmall)) hbad
  have hsupport : ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ A : J → Finset W,
        (∀ i, (A i).Nonempty) →
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
        (∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, 2 * k ∣ lengthSum L a b + q a + q b → used T a b = 0) →
        Fintype.card J + ∑ i, (A i).card ≤ Fintype.card W := by
    intro J iJ hJ A hne hd hz
    apply htough J hJ A hne hd
    intro i j hij a ha b hb hk'
    apply hz i j hij a ha b hb
    have hab : a ≠ b := fun e => disjoint_left.mp (hd i j hij) ha (e.symm ▸ hb)
    rw [← hlen a b hab]
    have hev := Nat.even_iff.mp (he a b)
    rw [show lengthSum M a b = 2 * halfDist M a b by unfold halfDist; omega]
    exact Nat.mul_dvd_mul_left _ hk'
  have hcounts (S) : L.count S < k := by
    unfold L
    rw [Multiset.count_filter]
    split
    · exact hml _ (by assumption)
    exact hp
  have hbound := strict_split_bound ht hk r L q hL hcL hcounts heL g hgap
    (Nat.add_sub_of_le hN) hrem hshort hbad
  have hlast (htop : L.card + 2 = 3*g) : 3*k + 5 ≤ 4*g := by
    obtain ⟨_,hr,_,_,hx,hr',_⟩ := top_split_ceiling ht hk r L q hL hcL heL g hgap
      (Nat.add_sub_of_le hN) hrem (by omega) hshort hbad
    omega
  have hstrong : 3*k + 3 ≤ 4*g := by
    by_cases ht : L.card + 2 = 3*g
    · have := hlast ht
      omega
    omega
  refine ⟨W,fw,dw,T,r,L,q,g,hw,hsize,ht,hL,hcL,heL,hcounts,fun a => hmul _,
    ⟨hmin,hgap,Nat.add_sub_of_le hN⟩,⟨⟨hstrong,hsplit,hdesc⟩,htwo⟩,heven,hrem,
    ⟨hthree,hbound,hlast,?_⟩,hdiam,?_,hsupport,hcopies,hbad⟩
  · exact ceiling_gap_bound ht hw hk r L q hL hcL heL (fun a b => by
      have := hdiam a b
      omega) g (Nat.add_sub_of_le hN) hrem hshort hbad
  rw [hcount] at hres
  exact hres

#print axioms reduced_obstruction
end
end HalfCuts
