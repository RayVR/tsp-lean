import ConnectedLayers
import Mathlib.Combinatorics.Hall.Basic

/-!
# One insertion in each tour

The orders of the two endpoints distinguish the units of demand.
A tour can use the edge in each of its two directions.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Hall's inequalities suffice to select one edge in each tour with exact multiplicities. -/
theorem insertion_assignment (P : I → Equiv.Perm V) (d : V → V → ℕ)
    (hc : (∑ i, ∑ j, d i j) = Fintype.card I)
    (hh : ∀ S : Finset (V × V), (∑ e ∈ S, d e.1 e.2) ≤
      #(univ.filter fun s => ∃ e ∈ S, permEdge (P s) e.1 e.2 = 1)) :
    ∃ f : I → V × V, (∀ s, permEdge (P s) (f s).1 (f s).2 = 1) ∧
      ∀ g : V → V → ℕ, (∑ s, g (f s).1 (f s).2) = ∑ i, ∑ j, d i j * g i j := by
  let D (e : V × V) := Fin (d e.1 e.2)
  let R (x : Sigma D) := univ.filter fun s => permEdge (P s) x.1.1 x.1.2 = 1
  have hcard : Fintype.card (Sigma D) = Fintype.card I := by
    rw [Fintype.card_sigma,Fintype.sum_prod_type]
    simpa only [D,Fintype.card_fin] using hc
  have hall (A : Finset (Sigma D)) : A.card ≤ (A.biUnion R).card := by
    let S := A.image Sigma.fst
    have hsub : A ⊆ S.sigma (fun e => (univ : Finset (D e))) :=
      fun x hx => mem_sigma.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    have hbound : A.card ≤ ∑ e ∈ S, d e.1 e.2 := by
      simpa only [card_sigma,card_univ,D,Fintype.card_fin] using card_le_card hsub
    refine (hbound.trans (hh S)).trans (card_le_card ?_)
    intro s hs
    obtain ⟨_,e,he,hp⟩ := mem_filter.mp hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  obtain ⟨h,hinj,hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective R).mp hall
  let e : Sigma D ≃ I :=
    Equiv.ofBijective h ((Fintype.bijective_iff_injective_and_card h).mpr ⟨hinj,hcard⟩)
  refine ⟨fun s => (e.symm s).1,fun s => ?_,fun g => ?_⟩
  · have huse : permEdge (P (e (e.symm s))) (e.symm s).1.1 (e.symm s).1.2 = 1 :=
      (mem_filter.mp (hmem _)).2
    rwa [e.apply_symm_apply] at huse
  · rw [Equiv.sum_comp e.symm (fun x => g x.1.1 x.1.2), Fintype.sum_sigma,
      Fintype.sum_prod_type]
    simp [D]

theorem permEdge_zero_or_one (hn : 3 ≤ Fintype.card V) {P : Equiv.Perm V}
    (hp : P.IsCycleOn Set.univ) (i j : V) :
    permEdge P i j = 0 ∨ permEdge P i j = 1 := by
  have hno (hi : P i = j) (hj : P j = i) : False := by
    have hf : P.IsCycleOn (↑(univ : Finset V) : Set V) := by simpa using hp
    have hd : Fintype.card V ∣ 2 := (hf.pow_apply_eq (mem_univ i)).mp
      (by rw [pow_two,Equiv.Perm.mul_apply,hi,hj])
    exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  by_cases hi : P i = j
  · have hji : P j ≠ i := hno hi
    exact .inr (by simp [permEdge,hi,hji])
  by_cases hj : P j = i <;> simp [permEdge,hi,hj]

private theorem permEdge_weighted_sum (P : Equiv.Perm V) (w : V → ℕ) :
    (∑ i, ∑ j, (w i + w j) * permEdge P i j) = 4 * ∑ i, w i := by
  have hl : (∑ i, ∑ j, w i * permEdge P i j) = 2 * ∑ i, w i := by
    simp only [← mul_sum,sum_permEdge_row,mul_comm _ 2]
  have hr : (∑ i, ∑ j, w j * permEdge P i j) = 2 * ∑ i, w i := by
    rw [sum_comm]
    simp_rw [show ∀ i j, w i * permEdge P j i = w i * permEdge P i j from
      fun i j => congrArg (w i * ·) (permEdge_comm P j i)]
    exact hl
  simp only [add_mul,sum_add_distrib,hl,hr]
  omega

omit [DecidableEq I] in
/-- A vertex weight condition makes the inequalities independent of the chosen decomposition. -/
theorem insertion_hall_of_weights (hn : 3 ≤ Fintype.card V)
    (P : I → Equiv.Perm V) (hP : ∀ s, (P s).IsCycleOn Set.univ)
    (d : V → V → ℕ) (w : V → ℕ) (hw : 0 < ∑ i, w i)
    (hle : ∀ i j, (2 * ∑ a, w a) * (d i j + d j i) ≤
      (w i + w j) * ∑ s, permEdge (P s) i j)
    (S : Finset (V × V)) :
    (∑ e ∈ S, d e.1 e.2) ≤
      #(univ.filter fun s => ∃ e ∈ S, permEdge (P s) e.1 e.2 = 1) := by
  let J := univ.filter fun s => ∃ e ∈ S, permEdge (P s) e.1 e.2 = 1
  let t (i j : V) := if (i,j) ∈ S then d i j else 0
  let K := 2 * ∑ i, w i
  have hpoint (i j : V) :
      K * (t i j + t j i) ≤ ∑ s ∈ J, (w i + w j) * permEdge (P s) i j := by
    by_cases h : (i,j) ∈ S ∨ (j,i) ∈ S
    · have he : (∑ s ∈ J, permEdge (P s) i j) = ∑ s, permEdge (P s) i j := by
        refine sum_subset (subset_univ J) ?_
        intro s _ hs
        rcases permEdge_zero_or_one hn (hP s) i j with h0|h1
        · exact h0
        exfalso
        apply hs
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases h with h|h
        · exact ⟨(i,j),h,h1⟩
        · exact ⟨(j,i),h,(permEdge_comm _ _ _).trans h1⟩
      rw [← mul_sum,he]
      refine le_trans (Nat.mul_le_mul_left K ?_) (hle i j)
      dsimp only [t]
      split <;> split <;> omega
    simp only [not_or] at h
    simp [t,h.1,h.2]
  have hsum := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hpoint i j
  have ht : (∑ i, ∑ j, t i j) = ∑ e ∈ S, d e.1 e.2 := by
    rw [← Fintype.sum_prod_type (fun e => t e.1 e.2)]
    simp [t,← sum_filter]
  have htotal : (∑ i, ∑ j, ∑ s ∈ J, (w i + w j) * permEdge (P s) i j) =
      J.card * (4 * ∑ i, w i) := by
    simp_rw [show ∀ i, (∑ j, ∑ s ∈ J, (w i + w j) * permEdge (P s) i j) =
      ∑ s ∈ J, ∑ j, (w i + w j) * permEdge (P s) i j from fun i => sum_comm]
    rw [sum_comm]
    simp [permEdge_weighted_sum]
  have ht' : (∑ i, ∑ j, t j i) = ∑ e ∈ S, d e.1 e.2 := sum_comm.trans ht
  rw [htotal] at hsum
  simp only [← mul_sum,sum_add_distrib,ht,ht'] at hsum
  change (∑ e ∈ S, d e.1 e.2) ≤ J.card
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4 * ∑ i, w i)
  unfold K at hsum
  nlinarith only [hsum]

#print axioms insertion_hall_of_weights
#print axioms insertion_assignment
end
end FractionalCuts
