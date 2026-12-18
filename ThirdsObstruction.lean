import ReducedObstruction

/-!
# Cuts with denominator three

A violation on a symmetric triple projection has a witness on at most 35 vertices.
The witness has from three to five internal edges, with repetitions.
Their total length and the sum of the leaf lengths add to one modulo three.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

theorem thirds_obstruction {V : Type} [Fintype V] [DecidableEq V]
    {U : V → V → V → ℝ} (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (hf : ¬ Denominator 3 (used U)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (T : W → W → W → ℝ) (r : W) (L : Multiset (Finset W)) (q : W → ℕ),
      3 ≤ Fintype.card W ∧ Fintype.card W ≤ 35 ∧ TripleWeights T ∧
      (∀ S ∈ L, large S ∧ r ∉ S) ∧
      (∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      (∀ a b, Even (lengthSum L a b + q a + q b)) ∧
      (∀ S, L.count S ≤ 2) ∧ (∀ a, q a ≤ 5) ∧
      3 ≤ L.toFinset.card ∧ L.card ≤ 5 ∧ (L.card + ∑ v, q v) % 3 = 1 ∧
      (∀ a b, lengthSum L a b < L.card) ∧
      (univ.filter fun a => ¬ 3 ∣ q a).card ≤ 7 ∧
      (∀ D : Finset W, Even (Fintype.card W + D.card) →
        (∀ S ∈ L, Odd (S.card + (D ∩ S).card)) →
        3 ≤ (D.filter fun a => ¬ 3 ∣ q a).card) ∧
      objective (fun a b => (armPrice 3 q (lengthSum L) a b : ℝ)) (used T) <
        (((L.card + ∑ v, q v) ⌈/⌉ 3 : ℕ) : ℝ) := by
  obtain ⟨W,fw,dw,T,r,L,q,g,hw,hsize,ht,hm,hc,he,hl,hq,⟨hg,hg',hn'⟩,
    ⟨hthree,hshort⟩,hdiam,hres,hcopies,hfail⟩ := reduced_obstruction hu hn (by decide) hf
  have htotal : (univ.filter fun a => ¬ 3 ∣ q a).card = ∑ a, residue 3 (q a) := by
    rw [card_filter]
    refine sum_congr rfl fun a _ => ?_
    unfold residue
    split <;> omega
  refine ⟨W,fw,dw,T,r,L,q,hw,by omega,ht,hm,hc,he,fun S => by have := hl S; omega,
    fun a => by have := hq a; omega,hthree,by omega,by omega,?_,by omega,?_,hfail⟩
  · intro a b
    have := hdiam a b
    omega
  intro D hD ho
  by_contra! hsmall
  let B := D.filter fun v => 3 ∣ q v
  have hB : B.card + (D.filter fun a => ¬ 3 ∣ q a).card = D.card := by
    unfold B
    rw [← card_union_of_disjoint (disjoint_filter_filter_neg ..), filter_union_filter_neg_eq]
  have hzero : (∑ a ∈ B, residue 3 (q a)) = 0 := by
    apply sum_eq_zero
    intro a ha
    have h := (mem_filter.mp ha).2
    unfold residue
    omega
  have h := hcopies D hD ho B (filter_subset _ _) (by omega)
  omega

#print axioms thirds_obstruction
end
end HalfCuts
