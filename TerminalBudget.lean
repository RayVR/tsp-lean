import TerminalResidues
import ResidualGeometry

/-!
# The minimum gap for a rounded price

A tree with branches has three disjoint terminal shores.
A gap of two permits at most two more internal cuts.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {q : V → ℕ} {D : V → V → ℕ} {A B C : Finset V} {P : Multiset (Finset V)}

theorem three_ends {k : ℕ} (hu : TripleWeights U) (hk : 3 ≤ k)
    (hdiam : ∀ i j, D i j + k ≤ 7)
    (hs : ∀ i j, D i j = D j i) (he : ∀ i j, Even (D i j + q i + q j))
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hp : ∀ S ∈ P, large S)
    (ht : ∀ S ∈ P, (A ⊆ S ∨ Disjoint A S) ∧
      (B ⊆ S ∨ Disjoint B S) ∧ (C ⊆ S ∨ Disjoint C S))
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b + lengthSum P a b)
    (hl : ∀ S ∈ P, ∀ T ∈ P, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) (hm : P.card ≤ 2) :
    3 ≤ weigh U (triError k q D) + spare U A + spare U B + spare U C +
      totalSpare U P + (P.card : ℝ) := by
  by_contra! hf
  have hd' (i j : V) : D i j =
      across A i j + across C i j + across B i j + lengthSum P i j := by rw [hd]; omega
  have hd'' (i j : V) : D i j =
      across B i j + across C i j + across A i j + lengthSum P i j := by rw [hd]; omega
  have hdC (i j : V) : D i j =
      across C i j + across A i j + across B i j + lengthSum P i j := by rw [hd]; omega
  have hna := terminal_neutral hu hk hs he ha hb hc hab hac hbc hp ht hd hf
  have hnb := terminal_neutral hu hk hs he hb hc ha hbc hab.symm hac.symm hp
    (fun S h => ⟨(ht S h).2.1,(ht S h).2.2,(ht S h).1⟩) hd'' (by linarith)
  have hnc := terminal_neutral hu hk hs he hc ha hb hac.symm hbc.symm hab hp
    (fun S h => ⟨(ht S h).2.2,(ht S h).1,(ht S h).2.1⟩) hdC (by linarith)
  rcases residual_geometry A B C P ha hb hc hp ht hl hm with h|h|h|h|h|h
  · exact (not_le.mpr hf)
      (paired_bound hu hk hs he ha hb hc hab hac hbc hna hnb hp h hd)
  · linarith only [hf,paired_bound hu hk hs he ha hc hb hac hab hbc.symm
      hna hnc hp h hd']
  · linarith only [hf,paired_bound hu hk hs he hb hc ha hbc hab.symm hac.symm
      hnb hnc hp h hd'']
  · exact (not_le.mpr hf) (separate_bound hu hk hdiam hs he ha hb hc hna hnb hd h)
  · linarith only [hf,separate_bound hu hk hdiam hs he ha hc hb hna hnc hd' h]
  · linarith only [hf,separate_bound hu hk hdiam hs he hb hc ha hnb hnc hd'' h]

/-- A tree with branches uses six or more units of internal length, cut slacks and price error. -/
theorem tree_six {k : ℕ} (hu : TripleWeights U) (hk : 3 ≤ k)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hd : ∀ a b, lengthSum L a b + k ≤ L.card + 2) (hc : 3 ≤ L.card) :
    6 ≤ weigh U (triError k q (lengthSum L)) + totalSpare U L + (L.card : ℝ) := by
  by_cases h : 6 ≤ L.card
  · have hn : (6:ℝ) ≤ L.card := by exact_mod_cast h
    linarith [error_nonneg hu k q (lengthSum L),totalSpare_nonneg hu L (fun S hS => (hm S hS).1)]
  obtain ⟨A,B,C,P,ha,hb,hc',hab,hac,hbc,hp,ht,hP,hsize,heq⟩ :=
    terminal_splits r L hm hl (by intro i j; have := hd i j; omega) hc
  have hv := three_ends hu hk (by intro i j; have := hd i j; omega)
    (length_symm L) he ha hb hc' hab hac hbc hp ht heq hP (by omega)
  have hs : totalSpare U L = totalSpare U (A ::ₘ B ::ₘ C ::ₘ P) := by
    refine totalSpare_eq hu (by simp; omega) ?_
    intro a b
    rw [heq]
    simp [lengthSum,add_assoc]
  rw [hs,hsize,Nat.cast_add,Nat.cast_ofNat]
  simp only [totalSpare,Multiset.map_cons,Multiset.sum_cons] at hv ⊢
  linarith

/-- Each violation has a gap of three or more units before division. -/
theorem violation_gap (hu : TripleWeights U) {k : ℕ} (hk : 0 < k)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hf : objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) (used U) <
        (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ)) :
    let n := L.card + ∑ v, q v
    let g := k * (n ⌈/⌉ k) - n
    3 ≤ g ∧ g < k ∧ L.card < 3 * g := by
  intro n g
  have hgk : g < k := by
    unfold g
    rw [Nat.ceilDiv_eq_add_pred_div]
    have := Nat.mul_div_le (n+k-1) k
    omega
  have hb := triangle_budget hu hk q L he hf
  change _ + _ + (L.card : ℝ) < 3 * (g : ℝ) at hb
  have hgt : (L.card : ℝ) < 3 * (g : ℝ) := by
    linarith [error_nonneg hu k q (lengthSum L),totalSpare_nonneg hu L (fun S hS => (hm S hS).1)]
  have ht : L.card < 3 * g := by exact_mod_cast hgt
  refine ⟨?_,hgk,ht⟩
  obtain ⟨hthree,hdiam,_⟩ := branch_obstruction hu.feasible hk r L q
    (fun S hs => ⟨(hm S hs).1.proper.1,(hm S hs).2⟩) hl he hf
  have hcard := hthree.trans L.toFinset_card_le
  change ∀ a b, lengthSum L a b + k ≤ L.card + g at hdiam
  by_contra! hg
  have h6 := tree_six hu (by omega : 3 ≤ k) r L q hm hl he
    (fun a b => (hdiam a b).trans (by omega)) hcard
  rw [show g = 2 by omega] at hb
  norm_num at hb
  exact (not_lt.mpr h6) hb

#print axioms tree_six
#print axioms violation_gap
end
end HalfCuts
