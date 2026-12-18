import TerminalResidues
import ResidualGeometry
import ReducedObstruction

/-!
# Cuts with denominator three

Each violating tree must have branches. The three ends supply the price bound
for all possible positions of the other two cuts.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {q : V → ℕ} {D : V → V → ℕ} {A B C : Finset V} {P : Multiset (Finset V)}

theorem three_ends (hu : TripleWeights U)
    (hs : ∀ i j, D i j = D j i) (he : ∀ i j, Even (D i j + q i + q j))
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hp : ∀ S ∈ P, large S)
    (ht : ∀ S ∈ P, (A ⊆ S ∨ Disjoint A S) ∧
      (B ⊆ S ∨ Disjoint B S) ∧ (C ⊆ S ∨ Disjoint C S))
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b + lengthSum P a b)
    (hl : ∀ S ∈ P, ∀ T ∈ P, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) (hm : P.card ≤ 2) :
    3 ≤ weigh U (triError 3 q D) + spare U A + spare U B + spare U C +
      totalSpare U P + (P.card : ℝ) := by
  by_contra! hf
  have hd' (i j : V) : D i j =
      across A i j + across C i j + across B i j + lengthSum P i j := by rw [hd]; omega
  have hd'' (i j : V) : D i j =
      across B i j + across C i j + across A i j + lengthSum P i j := by rw [hd]; omega
  have hdC (i j : V) : D i j =
      across C i j + across A i j + across B i j + lengthSum P i j := by rw [hd]; omega
  have hna := terminal_neutral hu hs he ha hb hc hab hac hbc hp ht hd hf
  have hnb := terminal_neutral hu hs he hb hc ha hbc hab.symm hac.symm hp
    (fun S h => ⟨(ht S h).2.1,(ht S h).2.2,(ht S h).1⟩) hd'' (by linarith)
  have hnc := terminal_neutral hu hs he hc ha hb hac.symm hbc.symm hab hp
    (fun S h => ⟨(ht S h).2.2,(ht S h).1,(ht S h).2.1⟩) hdC (by linarith)
  rcases residual_geometry A B C P ha hb hc hp ht hl hm with h|h|h|h|h|h
  · exact (not_le.mpr hf) (paired_bound hu hs he ha hb hc hab hac hbc hna hnb hp h hd)
  · linarith only [hf,paired_bound hu hs he ha hc hb hac hab hbc.symm hna hnc hp h hd']
  · linarith only [hf,paired_bound hu hs he hb hc ha hbc hab.symm hac.symm hnb hnc hp h hd'']
  · exact (not_le.mpr hf) (separate_bound hu hs he ha hb hc hna hnb hd h)
  · linarith only [hf,separate_bound hu hs he ha hc hb hna hnc hd' h]
  · linarith only [hf,separate_bound hu hs he hb hc ha hnb hnc hd'' h]

/-- A tree with branches uses six or more units of internal length, cut slacks and price error. -/
theorem tree_six (hu : TripleWeights U) (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hd : ∀ a b, lengthSum L a b < L.card) (hc : 3 ≤ L.card) :
    6 ≤ weigh U (triError 3 q (lengthSum L)) + totalSpare U L + (L.card : ℝ) := by
  by_cases h : 6 ≤ L.card
  · have hn : (6:ℝ) ≤ L.card := by exact_mod_cast h
    linarith [error_nonneg hu 3 q (lengthSum L),totalSpare_nonneg hu L (fun S hS => (hm S hS).1)]
  obtain ⟨A,B,C,P,ha,hb,hc',hab,hac,hbc,hp,ht,hP,hsize,heq⟩ :=
    terminal_splits r L hm hl hd hc
  have hv := three_ends hu (length_symm L) he ha hb hc' hab hac hbc hp ht heq hP (by omega)
  have hs : totalSpare U L = totalSpare U (A ::ₘ B ::ₘ C ::ₘ P) := by
    refine totalSpare_eq hu (by simp; omega) ?_
    intro a b
    rw [heq]
    simp [lengthSum,add_assoc]
  rw [hs,hsize,Nat.cast_add,Nat.cast_ofNat]
  simp only [totalSpare,Multiset.map_cons,Multiset.sum_cons] at hv ⊢
  linarith

/-- Each symmetric triple projection satisfies all cuts with denominator three. -/
theorem thirds (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) :
    Denominator 3 (used U) := by
  by_contra hf
  obtain ⟨W,fw,dw,T,r,L,q,g,_,_,ht,hm,hc,he,_,_,⟨hg,hg',hn'⟩,
    ⟨hthree,_⟩,hdiam,_,_,hfail⟩ := reduced_obstruction hu hn (by decide) hf
  have hcard : 3 ≤ L.card := hthree.trans L.toFinset_card_le
  have hl (a b : W) : lengthSum L a b < L.card := by have := hdiam a b; omega
  have hb := triangle_budget ht (by decide : 0 < 3) q L he hfail
  rw [← hn', Nat.add_sub_cancel_left, show g = 2 by omega] at hb
  norm_num at hb
  exact (not_lt.mpr (tree_six ht r L q hm hc he hl hcard)) hb

#print axioms tree_six
#print axioms thirds
end
end HalfCuts
