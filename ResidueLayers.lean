import NearEndMass
import FiveCuts
import DiameterTail

/-!
# Residue bounds from the two ends of a diameter

At distance `h` from an end, select the triples with two labels on the end shore.
A triple of error `e` can occur only when `d ≤ h + e`.
Here `d` is the minimum distance of a leaf length to a multiple of the denominator.
Each split supplies its slack at most one time.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

private theorem layer_count (d : ℕ) (e : ℝ) (he : 0 ≤ e) :
    (∑ h ∈ range d, if (d : ℝ) ≤ h + e then (1 : ℝ) else 0) ≤ e := by
  let T := (range d).filter (fun h : ℕ => (d : ℝ) ≤ h + e)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (T.card : ℝ) ≤ e
  by_cases ht : T.Nonempty
  · let i := T.min' ht
    have hi := mem_filter.mp (show i ∈ T from min'_mem _ ht)
    have hid := mem_range.mp hi.1
    have hsub : T ⊆ Ico i d :=
      fun j hj => mem_Ico.mpr ⟨min'_le _ _ hj,mem_range.mp (mem_filter.mp hj).1⟩
    have hh := card_le_card hsub
    rw [Nat.card_Ico] at hh
    have hc : (T.card : ℝ) + i ≤ d := by exact_mod_cast (show T.card + i ≤ d by omega)
    linarith only [hi.2,hc]
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
  exact he

private theorem two_end_layer (hu : TripleWeights U) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (d h : ℕ) (hd : ∀ i, d ≤ residue k (q i))
    {A B : Finset V} (ha : large A) (hb : large B) (hab : Disjoint A B)
    (hA : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j ≤ 2*h)
    (hB : ∀ i ∈ B, ∀ j ∈ B, lengthSum L i j ≤ 2*h) :
    4 ≤ weigh U (fun a b c =>
      if (d : ℝ) ≤ h + triError k q (lengthSum L) a b c then 1 else 0) +
        (spare U A + spare U B) := by
  let P (S : Finset V) := fun a b c => if 2 ≤ hits S a b c then (1:ℝ) else 0
  have hv : weigh U (P A + P B) ≤ weigh U (fun a b c =>
      if (d : ℝ) ≤ h + triError k q (lengthSum L) a b c then 1 else 0) := by
    apply weigh_le_distinct hu
    intro a b c hab' hac hbc
    have hdj := hits_disjoint (a := a) (b := b) (c := c) hab
    dsimp only [Pi.add_apply,P]
    by_cases h1 : 2 ≤ hits A a b c
    · have hz : ¬ 2 ≤ hits B a b c := by omega
      rw [if_pos h1,if_neg hz,if_pos (near_end_residue_error hk q L he d h hd hA hab' hac hbc h1)]
      simp
    rw [if_neg h1,zero_add]
    by_cases h2 : 2 ≤ hits B a b c
    · rw [if_pos h2,if_pos (near_end_residue_error hk q L he d h hd hB hab' hac hbc h2)]
    rw [if_neg h2]
    split <;> norm_num
  rw [map_add] at hv
  dsimp only [P] at hv
  linarith only [hv,near_end_mass_two hu ha,near_end_mass_two hu hb]

omit [DecidableEq V] in
private theorem middle_layer (hu : TripleWeights U) (hn : 4 ≤ Fintype.card V)
    (e : V → V → V → ℝ) (d h : ℕ)
    (hmid : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → (d : ℝ) ≤ h + e a b c) :
    4 ≤ weigh U (fun a b c => if (d : ℝ) ≤ h + e a b c then 1 else 0) := by
  have hh : weigh U (fun _ _ _ => (1:ℝ)) = Fintype.card V := by
    change payment U (fun _ _ _ => 1) / 2 = Fintype.card V
    linarith [payment_one hu]
  apply le_trans (b := weigh U (fun _ _ _ => (1:ℝ)))
  · rw [hh]
    exact_mod_cast hn
  apply weigh_le_distinct hu
  intro a b c hab hac hbc
  rw [if_pos (hmid a b c hab hac hbc)]

private theorem paired_spare (D d : ℕ) (P : ℕ → ℝ)
    (hpos : ∀ h < D, 0 ≤ P h) :
    (∑ h ∈ range d, if 2*h+1 < D then P h + P (D-1-h) else 0) ≤
      ∑ h ∈ range D, P h := by
  let f := fun h => if 2*h+1 < D then P h else 0
  let g := fun h => if 2*h+1 < D then P (D-1-h) else 0
  have hsub : (range d).filter (fun h => 2*h+1 < D) ⊆
      (range D).filter (fun h => 2*h+1 < D) := by
    intro h hh
    have hlt := (mem_filter.mp hh).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hlt⟩
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) ?_
  · intro h hh _
    have ht := mem_range.mp (mem_filter.mp hh).1
    exact add_nonneg (hpos h ht) (hpos _ (by omega))
  rw [sum_add_distrib,sum_filter,sum_filter]
  change (∑ h ∈ range D, f h) + (∑ h ∈ range D, g h) ≤ _
  rw [← sum_range_reflect g,← sum_add_distrib]
  apply sum_le_sum
  intro h hh
  have ht := mem_range.mp hh
  dsimp only [f,g]
  rw [show D - 1 - (D - 1 - h) = h by omega]
  split <;> split <;> first | omega | linarith [hpos h ht]

private theorem diameter_spare (hu : TripleWeights U) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, large S) (D : ℕ) (S : ℕ → Finset V)
    (hsub : (Multiset.range D).map S ≤ L) :
    ∑ h ∈ range D, spare U (S h) ≤ totalSpare U L := by
  obtain ⟨N,hN⟩ := Multiset.le_iff_exists_add.mp hsub
  have hn : 0 ≤ totalSpare U N := totalSpare_nonneg hu N (by
    intro T hT
    apply hm
    rw [hN]
    exact Multiset.mem_add.mpr (Or.inr hT))
  rw [hN,totalSpare,Multiset.map_add,Multiset.sum_add,Multiset.map_map]
  exact le_add_of_nonneg_right hn

/-- The minimum leaf residue costs four units of total error or slack
for each unit of distance to the nearest multiple. -/
theorem minimum_residue_bound (hu : TripleWeights U) (hn : 4 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (d : ℕ) (hd : ∀ i, d ≤ residue k (q i)) :
    4 * (d : ℝ) ≤ weigh U (triError k q (lengthSum L)) + totalSpare U L := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨u,v⟩,_,hdiam⟩ := exists_max_image (univ : Finset (V × V))
    (fun t => lengthSum L t.1 t.2) univ_nonempty
  let D := lengthSum L u v
  have hmax (i j) : lengthSum L i j ≤ D := hdiam (i,j) (mem_univ _)
  obtain ⟨S,A,hsub,hs,ha,hleft,hright⟩ := diameter_tail L hl u v hmax
  have hdata (h : ℕ) (hh : h < D) : large (A h) ∧ spare U (A h) = spare U (S h) := by
    have hl' := hm (S h) (hs h hh).1
    rw [(hs h hh).2.2.1]
    split
    · exact ⟨hl',rfl⟩
    · exact ⟨⟨hl'.2,by simpa using hl'.1⟩,spare_compl _ _⟩
  have hright' (h : ℕ) (hh : h < D) : ∀ w ∈ (A (D-1-h))ᶜ, ∀ z ∈ (A (D-1-h))ᶜ,
      lengthSum L w z ≤ 2*h := by
    intro w hw z hz
    have ht : D-1-h < D := by omega
    have hdw := hright _ ht w (mem_compl.mp hw) z (mem_compl.mp hz)
    change _ ≤ 2 * (D-1-(D-1-h)) at hdw
    omega
  let P := fun h => spare U (S h)
  let e := triError k q (lengthSum L)
  let B (h : ℕ) := fun i j l => if (d:ℝ) ≤ h + e i j l then (1:ℝ) else 0
  have hstep (h : ℕ) (_ : h ∈ range d) :
      4 ≤ weigh U (B h) + (if 2*h+1 < D then P h + P (D-1-h) else 0) := by
    split
    · rename_i hlt
      have hh : h < D := by omega
      have hv : D-1-h < D := by omega
      have hbig := (hdata _ hv).1
      have hbig' : large (A (D-1-h))ᶜ := ⟨hbig.2,by simpa using hbig.1⟩
      have hdis : Disjoint (A h) (A (D-1-h))ᶜ :=
        disjoint_left.mpr fun _ h1 h2 => mem_compl.mp h2 (ha h (D-1-h) (by omega) hv h1)
      have hb := two_end_layer hu hk q L he d h hd (hdata h hh).1 hbig' hdis
        (hleft h hh) (hright' h hh)
      rw [spare_compl,(hdata h hh).2,(hdata _ hv).2] at hb
      exact hb
    rename_i hge
    rw [add_zero]
    apply middle_layer hu hn
    intro a b c hab hac hbc
    by_cases hd2 : D ≤ 2*h
    · exact global_residue_error hk q L he d h hd (fun i j => (hmax i j).trans hd2) hab hac hbc
    have hh : h < D := by omega
    by_cases hA : 2 ≤ hits (A h) a b c
    · exact near_end_residue_error hk q L he d h hd (hleft h hh) hab hac hbc hA
    have hB : 2 ≤ hits (A h)ᶜ a b c := by have := hits_compl (A h) a b c; omega
    have hb := hright' h hh
    rw [show D-1-h = h by omega] at hb
    exact near_end_residue_error hk q L he d h hd hb hab hac hbc hB
  have htot := sum_le_sum hstep
  rw [sum_add_distrib,← map_sum,sum_const,card_range,nsmul_eq_mul,mul_comm _ (4:ℝ)] at htot
  apply htot.trans
  apply add_le_add
  · apply weigh_le hu
    intro a b c
    simp only [sum_apply,B]
    exact layer_count d (e a b c) (triError_nonneg _ _ _ _ _ _)
  · exact (paired_spare D d P (fun h hh => spare_nonneg hu (hm _ (hs h hh).1))).trans
      (diameter_spare hu L hm D S hsub)

#print axioms minimum_residue_bound


end
end HalfCuts
