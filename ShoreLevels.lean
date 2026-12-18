import SplitHeights
import LevelBand
import ParityShore

/-!
# The groups above a level on one side of a cut

A radius gives an interval on the path to the root.
The vertices above the level fall into groups with positive cost between distinct groups.
The vertices below it give one more group if this set is nonempty.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- The vertices with intervals above the selected level. -/
def upperShore (A : Finset V) (h b : V → ℕ) (t : ℕ) : Finset V :=
  A.filter fun i => t < h i - b i

/-- The vertices with intervals below the selected level. -/
def lowerShore (A : Finset V) (h b : V → ℕ) (t : ℕ) : Finset V :=
  A.filter fun i => h i + b i ≤ t

omit [Fintype V] [DecidableEq V] in
theorem upperShore_anti (A : Finset V) (h b : V → ℕ) {s t : ℕ} (hst : s ≤ t) :
    upperShore A h b t ⊆ upperShore A h b s := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hst.trans_lt (mem_filter.mp hi).2⟩

omit [Fintype V] [DecidableEq V] in
theorem lowerShore_mono (A : Finset V) (h b : V → ℕ) {s t : ℕ} (hst : s ≤ t) :
    lowerShore A h b s ⊆ lowerShore A h b t := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans hst⟩

/-- Keep the upper vertices of each split at this level. -/
def upperParts (A : Finset V) (r : V) (L : Multiset (Finset V)) (b : V → ℕ)
    (t : ℕ) (j : ↥(levelCuts L t)) : Finset V :=
  j.val ∩ upperShore A (lengthSum L r) b t

omit [Fintype V] in
/-- A branch contains an upper vertex because it has a vertex with radius zero. -/
theorem shore_parts (f : V → V → ℕ)
    (A : Finset V) (r : V) (hr : r ∉ A) (L : Multiset (Finset V)) (b : V → ℕ)
    (hs : ∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, b i = 0)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hf : ∀ i ∈ A, ∀ j ∈ A, f i j = 0 → lengthSum L i j ≤ b i + b j) (t : ℕ) :
    let h := lengthSum L r
    let X := upperParts A r L b t
    let H := upperShore A h b t
    let R := lowerShore A h b t
    (∀ j, (X j).Nonempty) ∧ (∀ j, X j ⊆ A) ∧
    (∀ j k, j ≠ k → Disjoint (X j) (X k)) ∧
    (∀ i, i ∈ H ↔ ∃ j, i ∈ X j) ∧
    (∀ j k, j ≠ k → ∀ u ∈ X j, ∀ v ∈ X k, 0 < f u v) ∧
    (∀ j, Disjoint R (X j)) ∧
    (∀ j, ∀ u ∈ R, ∀ v ∈ X j, 0 < f u v) ∧
    ∀ j, ∀ u ∈ X j, ∀ v ∈ A, v ∉ j.val → 2 * t < h u - b u + (h v - b v) →
      b v ≤ h v → 0 < f u v := by
  have hm : ∀ S ∈ L, S.Nonempty ∧ r ∉ S := by
    intro S hS
    exact ⟨(hs S hS).1,fun h => hr ((hs S hS).2.1 h)⟩
  let h := lengthSum L r
  let X := upperParts A r L b t
  have hsep (j) (u) (hu : u ∈ X j) (v) (hv : v ∈ A) (hn : v ∉ j.val)
      (hlt : 2 * t < h u - b u + (h v - b v)) (hval : b v ≤ h v) : 0 < f u v := by
    have hu' := mem_filter.mp (mem_inter.mp hu).2
    by_contra! hzero
    have hprice := hf u hu'.1 v hv (Nat.eq_zero_of_le_zero hzero)
    have hdist := levelCuts_distance hm hl j.property (mem_inter.mp hu).1 hn
    change _ ∧ t < h u - b u at hu'
    change h u + h v ≤ _ at hdist
    omega
  have hpd (j k : ↥(levelCuts L t)) (hne : j ≠ k) : Disjoint j.val k.val :=
    levelCuts_pairwise_disjoint hl t _ j.property _ k.property (fun e => hne (Subtype.ext e))
  refine ⟨?_,fun _ _ hv => (mem_filter.mp (mem_inter.mp hv).2).1,?_,?_,?_,?_,?_,hsep⟩
  · intro j
    obtain ⟨_,hsub,u,hu,hb⟩ := hs _ (levelCuts_mem j.property)
    have ht := (levelCuts_depth hm hl t).mpr ⟨_,j.property,hu⟩
    exact ⟨u,mem_inter.mpr ⟨hu,mem_filter.mpr ⟨hsub hu,by simpa [hb] using ht⟩⟩⟩
  · intro j k hj
    exact (hpd _ _ hj).mono (inter_subset_left) (inter_subset_left)
  · intro i
    constructor
    · intro hi
      have hv := (mem_filter.mp hi).2
      obtain ⟨S,hS,hiS⟩ := (levelCuts_depth hm hl t).mp (show t < lengthSum L r i by omega)
      exact ⟨⟨S,hS⟩,mem_inter.mpr ⟨hiS,hi⟩⟩
    rintro ⟨j,hj⟩
    exact (mem_inter.mp hj).2
  · intro j k hj u hu v hv
    have hu' := (mem_filter.mp (mem_inter.mp hu).2).2
    have hv' := mem_filter.mp (mem_inter.mp hv).2
    exact hsep _ _ hu _ hv'.1 (disjoint_left.mp (hpd _ _ hj).symm (mem_inter.mp hv).1)
      (by dsimp [h]; omega) (by dsimp [h]; omega)
  · intro j
    refine disjoint_left.mpr fun u hu hv => ?_
    have := (mem_filter.mp hu).2
    have := (mem_filter.mp (mem_inter.mp hv).2).2
    omega
  · intro j u hu v hv
    have huo := mem_filter.mp hu
    have hvo := mem_filter.mp (mem_inter.mp hv).2
    by_contra! he
    have hcost := hf u huo.1 v hvo.1 (Nat.eq_zero_of_le_zero he)
    have htri := lengthSum_triangle L r u v
    omega

/-- The upper and lower sets omit only vertices of the band. -/
theorem shore_partition (A : Finset V) (h b : V → ℕ) (t : ℕ) :
    (A ∩ levelBand h b t) = (A \ upperShore A h b t) \ lowerShore A h b t ∧
    A \ (A ∩ levelBand h b t) = upperShore A h b t ∪ lowerShore A h b t ∧
    A.card ≤ #(A ∩ levelBand h b t) + (lowerShore A h b t).card + (upperShore A h b t).card := by
  have he : A \ (A ∩ levelBand h b t) = upperShore A h b t ∪ lowerShore A h b t := by
    ext i
    by_cases hi : i ∈ A <;> simp [upperShore,lowerShore,levelBand,hi]
    omega
  refine ⟨?_,he,?_⟩
  · ext i
    by_cases hi : i ∈ A <;> simp [upperShore,lowerShore,levelBand,hi]
  have hc := card_sdiff_add_card_eq_card (inter_subset_left : A ∩ levelBand h b t ⊆ A)
  rw [he] at hc
  have hu := card_union_le (upperShore A h b t) (lowerShore A h b t)
  omega

omit [Fintype V] in
theorem upper_card {A : Finset V} {h b : V → ℕ} {t : ℕ} {J : Type} [Fintype J]
    (X : J → Finset V) (hcover : ∀ i, i ∈ upperShore A h b t ↔ ∃ j, i ∈ X j) :
    (upperShore A h b t).card ≤ ∑ j, (X j).card := by
  have he : upperShore A h b t = univ.biUnion X := by ext; simp [hcover]
  rw [he]
  exact card_biUnion_le

/-- The lower set gives one more group if it contains a vertex. -/
theorem shore_level_bound (hu : TripleWeights U) (f : V → V → ℕ)
    (hfs : ∀ i j, f i j = f j i)
    (A : Finset V) (r : V) (hr : r ∉ A) (L : Multiset (Finset V)) (b : V → ℕ)
    (hs : ∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, b i = 0)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hf : ∀ i ∈ A, ∀ j ∈ A, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (hA : 2 ≤ A.card)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun i j => (f i j : ℝ)) (used U) < 4)
    (t : ℕ) :
    let h := lengthSum L r
    let d := #(A ∩ levelBand h b t)
    2 * (levelCuts L t).card ≤ d + 3 ∧
      ((lowerShore A h b t).Nonempty → 2 * (levelCuts L t).card ≤ d + 1) := by
  have hap : A ≠ univ := fun he => hr (he.symm ▸ mem_univ _)
  have hane : A.Nonempty := card_pos.mp (by omega)
  let h := lengthSum L r
  let S := A ∩ levelBand h b t
  let X := upperParts A r L b t
  let R := lowerShore A h b t
  obtain ⟨hne,_,hdis,hpart,hsep,hrd,hrp,_⟩ := shore_parts f A r hr L b hs hl hf t
  have he : A \ S = upperShore A h b t ∪ R := (shore_partition A h b t).2.1
  have hS : S ⊆ A := inter_subset_left
  change 2 * (levelCuts L t).card ≤ S.card + 3 ∧
    (R.Nonempty → 2 * (levelCuts L t).card ≤ S.card + 1)
  by_cases hR : R.Nonempty
  · suffices hv : 2 * (levelCuts L t).card ≤ S.card + 1 from ⟨by omega,fun _ => hv⟩
    by_cases he0 : (levelCuts L t).card = 0
    · omega
    let Y : Option ↥(levelCuts L t) → Finset V
      | none => R
      | some j => X j
    have hc : 2 ≤ Fintype.card (Option ↥(levelCuts L t)) := by
      rw [Fintype.card_option,Fintype.card_coe]
      omega
    have hy : 2 * Fintype.card (Option ↥(levelCuts L t)) ≤ S.card + 3 := by
      apply hu.shore_component_bound f A S hane hap hS hc Y _ _ _ _ hbudget
      · rintro (_|j)
        · exact hR
        exact hne j
      · rintro (_|j) (_|k) hij
        · exact (hij rfl).elim
        · exact hrd k
        · exact (hrd j).symm
        exact hdis _ _ (fun h => hij (congrArg some h))
      · intro i
        rw [he,mem_union,hpart]
        constructor
        · rintro (⟨j,hj⟩ | hi)
          · exact ⟨some j,hj⟩
          · exact ⟨none,hi⟩
        rintro ⟨_|j,hj⟩
        · exact .inr hj
        · exact .inl ⟨j,hj⟩
      · rintro (_|j) (_|k) hij
        · exact (hij rfl).elim
        · exact hrp k
        · intro u hu v hv
          rw [hfs]
          exact hrp j _ hv _ hu
        exact hsep _ _ (fun h => hij (congrArg some h))
    rw [Fintype.card_option,Fintype.card_coe] at hy
    omega
  refine ⟨?_,fun h => (hR h).elim⟩
  by_cases hc : 2 ≤ (levelCuts L t).card
  · have hp (i) : i ∈ A \ S ↔ ∃ j, i ∈ X j := by
      rw [he,not_nonempty_iff_eq_empty.mp hR,union_empty]
      exact hpart i
    rw [← Fintype.card_coe]
    exact hu.shore_component_bound f A S hane hap hS (by rwa [Fintype.card_coe]) X
      hne hdis hp hsep hbudget
  omega

/-- At a level with an excess of three, each band vertex has an upper neighbor
of zero cost that satisfies the height bound. -/
theorem shore_level_collision (hu : TripleWeights U) (f : V → V → ℕ)
    (hfs : ∀ i j, f i j = f j i)
    (A : Finset V) (r : V) (hr : r ∉ A) (L : Multiset (Finset V)) (b : V → ℕ)
    (hs : ∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, b i = 0)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hf : ∀ i ∈ A, ∀ j ∈ A, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (hb : ∀ i ∈ A, b i ≤ lengthSum L r i) (hA : 2 ≤ A.card)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun i j => (f i j : ℝ)) (used U) < 4)
    (t : ℕ) (hex : 2 * (levelCuts L t).card = #(A ∩ levelBand (lengthSum L r) b t) + 3)
    (v : V) (hv : v ∈ A \ upperShore A (lengthSum L r) b t) :
    ∃ u ∈ upperShore A (lengthSum L r) b t, f u v = 0 ∧
      lengthSum L r u - b u + (lengthSum L r v - b v) ≤ 2 * t := by
  let h := lengthSum L r
  let H := upperShore A h b t
  let S := A ∩ levelBand h b t
  let X := upperParts A r L b t
  let J := ↥(levelCuts L t)
  have he : S = A \ H := by
    have he := (shore_partition A h b t).1
    have hlow := (shore_level_bound hu f hfs A r hr L b hs hl hf hA hbudget t).2
    have hc : lowerShore A h b t = ∅ :=
      not_nonempty_iff_eq_empty.mp fun hn => by have := hlow hn; dsimp [h] at *; omega
    rwa [hc,sdiff_empty] at he
  have hj : 2 ≤ Fintype.card J := by rw [Fintype.card_coe]; omega
  have hp : 0 < Fintype.card J := by omega
  obtain ⟨k,hk⟩ : ∃ k : J, ∀ j : J, v ∈ j.val → j = k := by
    by_cases hex : ∃ k : J, v ∈ k.val
    · obtain ⟨k,hk⟩ := hex
      refine ⟨k,fun j hj => ?_⟩
      by_contra hne
      exact disjoint_left.mp (levelCuts_pairwise_disjoint hl t _ j.property _ k.property
        (fun e => hne (Subtype.ext e))) hj hk
    obtain ⟨k⟩ := Fintype.card_pos_iff.mp hp
    exact ⟨k,fun j hj => (hex ⟨j,hj⟩).elim⟩
  have hvS : v ∈ S := he.symm ▸ hv
  obtain ⟨hne,_,hd,hpart,hsep,_,_,hfar⟩ := shore_parts f A r hr L b hs hl hf t
  by_contra! hn
  have hzero (j : J) (hjk : j ≠ k) (u) (hu : u ∈ X j) : 0 < f u v := by
    by_contra! hz
    have hcost := Nat.eq_zero_of_le_zero hz
    have hgt := hn u ((hpart u).mpr ⟨j,hu⟩) hcost
    exact (hfar j u hu v (mem_sdiff.mp hv).1 (fun hvj => hjk (hk j hvj)) hgt
      (hb _ (mem_sdiff.mp hv).1)).ne' hcost
  let Y (j : J) := if j = k then insert v (X j) else X j
  have hy (j : J) (x : V) : x ∈ Y j ↔ x ∈ X j ∨ (x = v ∧ j = k) := by
    by_cases hj : j = k <;> simp [Y,hj,or_comm]
  have hyne (j : J) : (Y j).Nonempty := (hne j).mono fun x hx => (hy j x).mpr (.inl hx)
  have hnX (j : J) : v ∉ X j := fun hh => (mem_sdiff.mp hv).2 ((hpart _).mpr ⟨j,hh⟩)
  have hyd (i j : J) (hij : i ≠ j) : Disjoint (Y i) (Y j) := by
    apply disjoint_left.mpr
    intro x hxi hxj
    rcases (hy i x).mp hxi with hix | ⟨heq,hik⟩ <;>
      rcases (hy j x).mp hxj with hjx | ⟨heq',hjk⟩
    · exact disjoint_left.mp (hd i j hij) hix hjx
    · exact hnX i (heq' ▸ hix)
    · exact hnX j (heq ▸ hjx)
    · exact hij (hik.trans hjk.symm)
  have hcover (x) : x ∈ A \ S.erase v ↔ ∃ j, x ∈ Y j := by
    have hsub : H ⊆ A := filter_subset _ _
    rw [he]
    simp only [hy,mem_sdiff,mem_erase]
    by_cases hx : x = v
    · subst x
      exact iff_of_true ⟨(mem_sdiff.mp hv).1,fun h => h.1 rfl⟩ ⟨k,.inr ⟨rfl,rfl⟩⟩
    simp only [hx,false_and,or_false,ne_eq,not_false_eq_true,true_and]
    rw [← hpart]
    change _ ↔ x ∈ H
    specialize hsub (a := x)
    tauto
  have hcost (i j : J) (hij : i ≠ j) (x) (hx : x ∈ Y i) (y) (hy' : y ∈ Y j) :
      0 < f x y := by
    rcases (hy i x).mp hx with hx'|⟨heq,hik⟩ <;>
      rcases (hy j y).mp hy' with hy''|⟨heq',hjk⟩
    · exact hsep i j hij x hx' y hy''
    · rw [heq']
      exact hzero i (fun h => hij (h.trans hjk.symm)) _ hx'
    · rw [heq,hfs]
      exact hzero j (fun h => hij (hik.trans h.symm)) _ hy''
    · exact (hij (hik.trans hjk.symm)).elim
  have hbound := hu.shore_component_bound f A (S.erase v) (card_pos.mp (by omega))
    (fun h => hr (h.symm ▸ mem_univ _)) ((erase_subset _ _).trans inter_subset_left)
    hj Y hyne hyd hcover hcost hbudget
  rw [Fintype.card_coe,card_erase_of_mem hvS] at hbound
  change 2 * (levelCuts L t).card = S.card + 3 at hex
  omega

#print axioms shore_parts
#print axioms shore_level_bound
#print axioms shore_level_collision

end
end HalfCuts
