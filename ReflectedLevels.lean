import ShoreLevels
import CompensatedSum

/-!
# Reflected levels with the same upper vertices

A level with three units of excess lies in the upper half of an interval.
Reflection gives a distinct lower level with at most one unit of excess.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- The set of upper vertices determines an interval of levels. -/
private def intervalTotal (A H : Finset V) (a : V → ℕ) : ℕ :=
  (A \ H).sup a + if hn : H.Nonempty then H.inf' hn a else 0

theorem reflected_shore_level (hu : TripleWeights U) (f : V → V → ℕ)
    (hfs : ∀ i j, f i j = f j i)
    (A : Finset V) (r : V) (hr : r ∉ A) (L : Multiset (Finset V)) (b : V → ℕ)
    (hs : ∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, b i = 0)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hf : ∀ i ∈ A, ∀ j ∈ A, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (hb : ∀ i ∈ A, b i ≤ lengthSum L r i) (hA : 2 ≤ A.card)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun i j => (f i j : ℝ)) (used U) < 4)
    (t : ℕ) (hex : 2 * (levelCuts L t).card = #(A ∩ levelBand (lengthSum L r) b t) + 3) :
    let h := lengthSum L r
    let H := upperShore A h b
    let a := fun i => h i - b i
    let s := intervalTotal A (H t) a - 1 - t
    s < t ∧ H s = H t ∧ s + t + 1 = intervalTotal A (H t) a ∧
      2 * (levelCuts L s).card < #(A ∩ levelBand h b s) + 2 := by
  let h := lengthSum L r
  let H := upperShore A h b
  let a := fun i => h i - b i
  let S := fun x => A ∩ levelBand h b x
  change 2 * (levelCuts L t).card = (S t).card + 3 at hex
  have hbound := shore_level_bound hu f hfs A r hr L b hs hl hf hA hbudget
  have hlow : lowerShore A h b t = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hne
    have hle : 2 * (levelCuts L t).card ≤ (S t).card + 1 := (hbound t).2 hne
    omega
  have heS (s : ℕ) (hle : s ≤ t) : S s = A \ H s := by
    have hlower := lowerShore_mono A h b hle
    rw [hlow,subset_empty] at hlower
    exact ((shore_partition A h b s).1).trans (by rw [hlower,sdiff_empty])
  have hnH : (H t).Nonempty := by
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (levelCuts L t).card)
    obtain ⟨i,hi⟩ := (shore_parts f A r hr L b hs hl hf t).1 ⟨j,hj⟩
    exact ⟨i,(mem_inter.mp hi).2⟩
  have hnc : (A \ H t).Nonempty := by
    rw [← heS t le_rfl,← card_pos]
    omega
  let lo := (A \ H t).sup a
  let hi := (H t).inf' hnH a
  have hlo : lo ≤ t := by
    apply Finset.sup_le
    intro x hx
    exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have hhi : t < hi := by
    change t + 1 ≤ hi
    apply Finset.le_inf'
    intro x hx
    exact (mem_filter.mp hx).2
  obtain ⟨v,hv,hloeq⟩ := exists_mem_eq_sup _ hnc a
  have half (s) (hh : H s = H t) (hbad : 2 * (levelCuts L s).card = (S s).card + 3) :
      hi + lo ≤ 2 * s := by
    obtain ⟨i,hi',_,hgt⟩ := shore_level_collision hu f hfs A r hr L b hs hl hf hb hA hbudget s
      hbad v (show v ∈ A \ H s by rwa [hh])
    have hmem : i ∈ H s := hi'
    rw [hh] at hmem
    have hmin : hi ≤ a i := inf'_le _ hmem
    have hmax : lo = a v := hloeq
    change a i + a v ≤ 2 * s at hgt
    omega
  have hside := half t rfl hex
  let s := intervalTotal A (H t) a - 1 - t
  have htot : intervalTotal A (H t) a = lo + hi := by simp only [intervalTotal,dif_pos hnH]; rfl
  have heq : s + t + 1 = intervalTotal A (H t) a := by dsimp [s]; omega
  have hst : s < t := by omega
  have he : H s = H t := by
    apply Subset.antisymm _ (upperShore_anti A h b hst.le)
    intro i hsi
    apply Classical.byContradiction
    intro hti
    have hiout : i ∈ A \ H t := mem_sdiff.mpr ⟨(mem_filter.mp hsi).1,hti⟩
    have hle : a i ≤ lo := Finset.le_sup hiout
    have hlt : s < a i := (mem_filter.mp hsi).2
    omega
  have heS' : S s = S t := by rw [heS s hst.le,he,heS t le_rfl]
  refine ⟨hst,he,heq,?_⟩
  change 2 * (levelCuts L s).card < (S s).card + 2
  have hle : 2 * (levelCuts L s).card ≤ (S s).card + 3 := (hbound s).1
  apply lt_of_not_ge
  intro hbad
  have hside' := half s he (by rw [heS'] at hle hbad ⊢; omega)
  omega

omit [Fintype V] in
private theorem level_count_to {K : ℕ} (L : Multiset (Finset V)) (hle : L.card ≤ K) :
    (∑ t ∈ range K, 2 * (levelCuts L t).card) = 2 * L.card := by
  rw [← mul_sum]
  apply congrArg (2 * ·)
  refine (sum_subset (range_mono hle) ?_).symm.trans (levelCuts_card_sum L)
  intro t _ ht
  apply card_eq_zero.mpr
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨S,hs⟩
  have hlt := (mem_filter.mp hs).2.2
  exact ht (mem_range.mpr (hlt.trans_le (Multiset.card_le_card (Multiset.filter_le _ _))))

/-- On an initial segment, the band cardinalities plus two units for each level
cover two units for each split. -/
theorem shore_level_sum (hu : TripleWeights U) (f : V → V → ℕ)
    (hfs : ∀ i j, f i j = f j i)
    (A : Finset V) (r : V) (hr : r ∉ A) (L : Multiset (Finset V)) (b : V → ℕ)
    (hs : ∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, b i = 0)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hf : ∀ i ∈ A, ∀ j ∈ A, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (hb : ∀ i ∈ A, b i ≤ lengthSum L r i) (hA : 2 ≤ A.card)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun i j => (f i j : ℝ)) (used U) < 4)
    {K : ℕ} (hK : L.card ≤ K) (P : ℕ → Prop) [DecidablePred P]
    (hdown : ∀ t < K, P t → ∀ s < t, P s) :
    2 * L.card ≤ ∑ t ∈ range K,
      if P t then #(A ∩ levelBand (lengthSum L r) b t) + 2 else 2 * (levelCuts L t).card := by
  let h := lengthSum L r
  let H := upperShore A h b
  let a := fun i => h i - b i
  let u := fun t => intervalTotal A (H t) a - 1 - t
  let p := fun t => 2 * (levelCuts L t).card
  let q := fun t => if P t then #(A ∩ levelBand h b t) + 2 else p t
  have hle (t) : p t ≤ #(A ∩ levelBand h b t) + 3 :=
    (shore_level_bound hu f hfs A r hr L b hs hl hf hA hbudget t).1
  have hbad (t) (ht : q t < p t) :
      P t ∧ p t = #(A ∩ levelBand h b t) + 3 := by
    dsimp only [q] at ht
    split_ifs at ht with hp
    · exact ⟨hp,by have := hle t; omega⟩
    exact (lt_irrefl _ ht).elim
  have href (t) (ht : q t < p t) : u t < t ∧ H (u t) = H t ∧
      u t + t + 1 = intervalTotal A (H t) a ∧ p (u t) < #(A ∩ levelBand h b (u t)) + 2 :=
    reflected_shore_level hu f hfs A r hr L b hs hl hf hb hA hbudget t (hbad t ht).2
  rw [← level_count_to L hK]
  refine compensated_sum (range K) p q ?_ ⟨u,?_,?_⟩
  · intro t _
    dsimp only [q]
    split_ifs <;> have := hle t <;> omega
  · intro t ht hp
    obtain ⟨hs,_,_,hgood⟩ := href t hp
    have htk := mem_range.mp ht
    refine ⟨mem_range.mpr (hs.trans htk),?_⟩
    rw [show q (u t) = _ from if_pos (hdown t htk (hbad t hp).1 _ hs)]
    exact hgood
  intro t ht s hs he
  obtain ⟨_,ht',ht'',_⟩ := href t (mem_filter.mp ht).2
  obtain ⟨_,hs',hs'',_⟩ := href s (mem_filter.mp hs).2
  rw [← ht',he,hs'] at ht''
  omega

#print axioms reflected_shore_level
#print axioms shore_level_sum

end
end HalfCuts
