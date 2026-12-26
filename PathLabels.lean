import LocalAssignment
import Mathlib.Data.ZMod.Basic

/-!
# Labels on successive vertices

A partial successor map without cycles admits prescribed increments.
On a tour the increments must have sum zero.
For unit increments modulo s, each closed set of a permutation
has size divisible by s.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

variable {V : Type} [DecidableEq V] {P : Finset V} {f : V → V} {s : ℕ}

theorem path_increments {G : Type} [AddCommGroup G] (d : V → G)
    (hfree : ∀ T ⊆ P, (∀ i ∈ T, f i ∈ T) → T = ∅) :
    ∃ h : V → G, ∀ i ∈ P, h (f i) = h i + d i := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : P.Nonempty
    · obtain ⟨v,hv,hfirst⟩ := first_vertex h Subset.rfl hfree
      obtain ⟨l,hl⟩ := ih _ (erase_ssubset hv)
        (fun T ht => hfree T (ht.trans (erase_subset _ _)))
      refine ⟨Function.update l v (l (f v) - d v),?_⟩
      intro i hi
      rw [Function.update_of_ne (hfirst i hi)]
      by_cases he : i = v
      · subst i
        simp
      rw [Function.update_of_ne he,hl i (mem_erase.mpr ⟨he,hi⟩)]
    exact ⟨0,fun i hi => False.elim (h ⟨i,hi⟩)⟩

theorem cycle_multiple (h : V → ZMod s) (hf : Set.InjOn f P)
    (ht : ∀ i ∈ P, f i ∈ P) (ha : ∀ i ∈ P, h (f i) = h i + 1) :
    s ∣ P.card := by
  have he : P.image f = P := eq_of_subset_of_card_le (image_subset_iff.mpr ht)
    (card_image_iff.mpr hf).ge
  have hv : (∑ i ∈ P, (h i + 1)) = ∑ i ∈ P, h i := calc
    _ = ∑ i ∈ P, h (f i) := sum_congr rfl fun i hi => (ha i hi).symm
    _ = ∑ i ∈ P.image f, h i := (sum_image hf).symm
    _ = _ := by rw [he]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,add_eq_left] at hv
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hv
#print axioms path_increments
#print axioms cycle_multiple

/-- Each tour admits the prescribed increments when their sum is zero. -/
theorem tour_increments [Fintype V] {G : Type} [AddCommGroup G]
    (c : V → V → ℝ) {a : V} {l : List V} (hl : IsTour a l) {d : V → G} (hd : ∑ v, d v = 0) :
    ∃ (h : V → G) (σ : Equiv.Perm V), (∀ i, h (σ i) = h i + d i) ∧
      (∑ i, c i (σ i)) = pathCost c a l a := by
  obtain ⟨σ,hconn,he⟩ := tour_successor c hl
  have hfree (T : Finset V) (ht : T ⊆ univ.erase a) (hc : ∀ i ∈ T, σ i ∈ T) : T = ∅ := by
    by_contra hn
    have h := hconn T (nonempty_iff_ne_empty.mpr hn) hc
    have ha : a ∈ T := by rw [h]; exact mem_univ _
    exact (mem_erase.mp (ht ha)).1 rfl
  obtain ⟨h,hh⟩ := path_increments d hfree
  refine ⟨h,σ,?_,he⟩
  have hzero : (∑ i, (h i + d i)) = ∑ i, h (σ i) := by
    rw [sum_add_distrib,hd,add_zero,Equiv.sum_comp σ]
  have hpart := sum_congr (s₁ := univ.erase a) rfl hh
  intro i
  by_cases hia : i = a
  · subst i
    rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add univ (fun j => h (σ j)) (mem_univ a),
      hpart] at hzero
    exact (add_left_cancel hzero).symm
  exact hh i (mem_erase.mpr ⟨hia,mem_univ _⟩)

/-- If the order is a multiple of the modulus, each step of a tour
advances a label. There is no exceptional step at the end. -/
theorem tour_labels [Fintype V] (c : V → V → ℝ) {a : V} {l : List V}
    (hl : IsTour a l) (hs : s ∣ Fintype.card V) :
    ∃ (h : V → ZMod s) (σ : Equiv.Perm V), (∀ i, h (σ i) = h i + 1) ∧
      (∑ i, c i (σ i)) = pathCost c a l a := by
  apply tour_increments (d := fun _ => (1 : ZMod s)) c hl
  rw [sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.natCast_zmod_eq_zero_iff_dvd]
  exact hs

#print axioms tour_increments
#print axioms tour_labels

end
end RailBridge.Layers
