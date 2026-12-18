import ReflectedLevels
import PairedShore

/-!
# Complementary levels on the two shores

Compare a level with the opposite level on the other shore.
The two upper sets have positive cost between them.
The count on the two shores uses the same two units of slack.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

private theorem paired_level_empty_lower
    (hu : TripleWeights U) (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (A : Finset V) (r : V) (hr : r ∉ A) (L : Multiset (Finset V)) (b : V → ℕ)
    (hs : ∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, b i = 0)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hf : ∀ i ∈ A, ∀ j ∈ A, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (B : Finset V) (z : V) (hz : z ∉ B) (R : Multiset (Finset V)) (c : V → ℕ)
    (ht : ∀ S ∈ R, S.Nonempty ∧ S ⊆ B ∧ ∃ i ∈ S, c i = 0)
    (hm : ∀ S ∈ R, ∀ T ∈ R, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hg : ∀ i ∈ B, ∀ j ∈ B, f i j = 0 → lengthSum R i j ≤ c i + c j)
    (hcomp : B = Aᶜ) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun i j => (f i j : ℝ)) (used U) < 4)
    (s t : ℕ)
    (hcross : ∀ i ∈ A, ∀ j ∈ B, f i j = 0 →
      lengthSum L r i + lengthSum R z j ≤ b i + c j + (s + t + 1))
    (hempty : lowerShore A (lengthSum L r) b s = ∅)
    (hhigh : (upperShore B (lengthSum R z) c t).Nonempty) :
    2 * (levelCuts L s).card + 2 * (levelCuts R t).card ≤
      #(A ∩ levelBand (lengthSum L r) b s) + #(B ∩ levelBand (lengthSum R z) c t) + 2 := by
  subst B
  let X := upperParts A r L b s
  let Y := upperParts Aᶜ z R c t
  let D := lowerShore Aᶜ (lengthSum R z) c t
  obtain ⟨hneX,hXA,hXd,hX,hXX,_,_,_⟩ := shore_parts f A r hr L b hs hl hf s
  obtain ⟨hneY,hYB,hYd,hY,hYY,hDY,hDYp,_⟩ := shore_parts f Aᶜ z hz R c ht hm hg t
  obtain ⟨v,hv⟩ := hhigh
  obtain ⟨j,_⟩ := (hY v).mp hv
  have hJ : 1 ≤ Fintype.card ↥(levelCuts R t) := Fintype.card_pos_iff.mpr ⟨j⟩
  have hXY (i j) (u) (hu : u ∈ X i) (v) (hv : v ∈ Y j) : 0 < f u v := by
    by_contra! h
    have h1 := mem_filter.mp (mem_inter.mp hu).2
    have h2 := mem_filter.mp (mem_inter.mp hv).2
    have hh := hcross u h1.1 v h2.1 (Nat.eq_zero_of_le_zero h)
    omega
  have hc := hu.paired_shore_bound f hfs A D hA hB hJ X Y hneX hneY hXA hYB
    (filter_subset _ _) hXd hYd hDY hXX hYY hXY hDYp hbudget
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  have hcA := (shore_partition A (lengthSum L r) b s).2.2
  have hcB := (shore_partition Aᶜ (lengthSum R z) c t).2.2
  rw [hempty,card_empty] at hcA
  have ha := upper_card X hX
  have hd := upper_card Y hY
  dsimp only [D] at hc
  omega

private theorem paired_level
    (hu : TripleWeights U) (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (A : Finset V) (r : V) (hr : r ∉ A) (L : Multiset (Finset V)) (b : V → ℕ)
    (hs : ∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, b i = 0)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hf : ∀ i ∈ A, ∀ j ∈ A, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (B : Finset V) (z : V) (hz : z ∉ B) (R : Multiset (Finset V)) (c : V → ℕ)
    (ht : ∀ S ∈ R, S.Nonempty ∧ S ⊆ B ∧ ∃ i ∈ S, c i = 0)
    (hm : ∀ S ∈ R, ∀ T ∈ R, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hg : ∀ i ∈ B, ∀ j ∈ B, f i j = 0 → lengthSum R i j ≤ c i + c j)
    (hcomp : B = Aᶜ) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun i j => (f i j : ℝ)) (used U) < 4)
    (s t : ℕ)
    (hcross : ∀ i ∈ A, ∀ j ∈ B, f i j = 0 →
      lengthSum L r i + lengthSum R z j ≤ b i + c j + (s + t + 1)) :
    let X := upperShore A (lengthSum L r) b s
    let Y := upperShore B (lengthSum R z) c t
    let u := #(A ∩ levelBand (lengthSum L r) b s)
    let v := #(B ∩ levelBand (lengthSum R z) c t)
    (if X.Nonempty ∧ ¬Y.Nonempty then u + 2 else 2 * (levelCuts L s).card) +
      (if Y.Nonempty ∧ ¬X.Nonempty then v + 2 else 2 * (levelCuts R t).card) ≤ u + v + 2 := by
  have hbudget' : cutWeight (used U) B + 2 * objective (fun i j => (f i j : ℝ)) (used U) < 4 := by
    rwa [hcomp,cutWeight_compl hu.symmetric]
  let X := upperShore A (lengthSum L r) b s
  let Y := upperShore B (lengthSum R z) c t
  have hX0 (hx : ¬X.Nonempty) : (levelCuts L s).card = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨D,hD⟩ := card_pos.mp h
    obtain ⟨i,hi⟩ := (shore_parts f A r hr L b hs hl hf s).1 ⟨D,hD⟩
    exact hx ⟨i,(mem_inter.mp hi).2⟩
  have hY0 (hy : ¬Y.Nonempty) : (levelCuts R t).card = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨D,hD⟩ := card_pos.mp h
    obtain ⟨i,hi⟩ := (shore_parts f B z hz R c ht hm hg t).1 ⟨D,hD⟩
    exact hy ⟨i,(mem_inter.mp hi).2⟩
  dsimp only
  by_cases hx : X.Nonempty
  · by_cases hy : Y.Nonempty
    · rw [if_neg (fun h => h.2 hy),if_neg (fun h => h.2 hx)]
      by_cases h1 : (lowerShore A (lengthSum L r) b s).Nonempty
      · by_cases h2 : (lowerShore B (lengthSum R z) c t).Nonempty
        · have ha := (shore_level_bound hu f hfs A r hr L b hs hl hf hA hbudget s).2 h1
          have hb := (shore_level_bound hu f hfs B z hz R c ht hm hg hB hbudget' t).2 h2
          omega
        have hcross' (i) (hi : i ∈ B) (j) (hj : j ∈ A) (hz : f i j = 0) :
            lengthSum R z i + lengthSum L r j ≤ c i + b j + (t+s+1) := by
          have := hcross j hj i hi ((hfs j i).trans hz)
          omega
        have ha := paired_level_empty_lower hu f hfs B z hz R c ht hm hg A r hr L b hs hl hf
          (by rw [hcomp,compl_compl]) hB hA hbudget' t s hcross' (not_nonempty_iff_eq_empty.mp h2) hx
        omega
      exact paired_level_empty_lower hu f hfs A r hr L b hs hl hf B z hz R c ht hm hg
        hcomp hA hB hbudget s t hcross (not_nonempty_iff_eq_empty.mp h1) hy
    rw [if_pos ⟨hx,hy⟩,if_neg (fun h => h.2 hx),hY0 hy]
    omega
  rw [if_neg (fun h => hx h.1),hX0 hx]
  by_cases hy : Y.Nonempty
  · rw [if_pos ⟨hy,hx⟩]
    omega
  rw [if_neg (fun h => hy h.1),hY0 hy]
  omega

/-- The total radius plus the allowance across the cut bounds the split count. -/
theorem paired_level_budget
    (hu : TripleWeights U) (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (A : Finset V) (r : V) (hr : r ∉ A) (L : Multiset (Finset V)) (b : V → ℕ)
    (hs : ∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, b i = 0)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hf : ∀ i ∈ A, ∀ j ∈ A, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (B : Finset V) (z : V) (hz : z ∉ B) (R : Multiset (Finset V)) (c : V → ℕ)
    (ht : ∀ S ∈ R, S.Nonempty ∧ S ⊆ B ∧ ∃ i ∈ S, c i = 0)
    (hm : ∀ S ∈ R, ∀ T ∈ R, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hg : ∀ i ∈ B, ∀ j ∈ B, f i j = 0 → lengthSum R i j ≤ c i + c j)
    (hcomp : B = Aᶜ) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun i j => (f i j : ℝ)) (used U) < 4)
    (hb : ∀ i ∈ A, b i ≤ lengthSum L r i) (hc : ∀ j ∈ B, c j ≤ lengthSum R z j)
    {K : ℕ} (hL : L.card ≤ K) (hR : R.card ≤ K)
    (hcross : ∀ i ∈ A, ∀ j ∈ B, f i j = 0 →
      lengthSum L r i + lengthSum R z j ≤ b i + c j + K) :
    L.card + R.card ≤ (∑ i, b i) + (∑ j, c j) + K := by
  let X := upperShore A (lengthSum L r) b
  let Y := upperShore B (lengthSum R z) c
  let p := fun s => (X s).Nonempty ∧ ¬(Y (K-1-s)).Nonempty
  let q := fun t => (Y t).Nonempty ∧ ¬(X (K-1-t)).Nonempty
  have hp (s) (_ : s < K) (h : p s) (u) (hu : u < s) : p u :=
    ⟨h.1.mono (upperShore_anti _ _ _ hu.le),fun hh => h.2 (hh.mono
      (upperShore_anti _ _ _ (by omega)))⟩
  have hq (t) (_ : t < K) (h : q t) (u) (hu : u < t) : q u :=
    ⟨h.1.mono (upperShore_anti _ _ _ hu.le),fun hh => h.2 (hh.mono
      (upperShore_anti _ _ _ (by omega)))⟩
  have hbudget' : cutWeight (used U) B + 2 * objective (fun i j => (f i j : ℝ)) (used U) < 4 := by
    rwa [hcomp,cutWeight_compl hu.symmetric]
  let u := fun s => #(A ∩ levelBand (lengthSum L r) b s)
  let v := fun t => #(B ∩ levelBand (lengthSum R z) c t)
  let F := fun s => if p s then u s + 2 else 2 * (levelCuts L s).card
  let G := fun t => if q t then v t + 2 else 2 * (levelCuts R t).card
  have hleft : 2 * L.card ≤ ∑ s ∈ range K, F s :=
    shore_level_sum hu f hfs A r hr L b hs hl hf hb hA hbudget hL p hp
  have hright : 2 * R.card ≤ ∑ t ∈ range K, G t :=
    shore_level_sum hu f hfs B z hz R c ht hm hg hc hB hbudget' hR q hq
  have hpair (s) (hsK : s ∈ range K) : F s + G (K-1-s) ≤ u s + v (K-1-s) + 2 := by
    have hlt := mem_range.mp hsK
    have hk : s + (K-1-s) + 1 = K := by omega
    have h := paired_level hu f hfs A r hr L b hs hl hf B z hz R c ht hm hg hcomp hA hB
      hbudget s (K-1-s) (by rw [hk]; exact hcross)
    dsimp only [F,G,p,q]
    rw [show K-1-(K-1-s) = s by omega]
    exact h
  have hall := sum_le_sum hpair
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_range_reflect G,
    sum_range_reflect v,sum_const,card_range,smul_eq_mul] at hall
  have huB : ∑ s ∈ range K, u s ≤ 2 * ∑ i, b i :=
    le_trans (sum_le_sum fun _ _ => card_le_card inter_subset_right) (total_band _ _ _)
  have hvB : ∑ t ∈ range K, v t ≤ 2 * ∑ j, c j :=
    le_trans (sum_le_sum fun _ _ => card_le_card inter_subset_right) (total_band _ _ _)
  omega

#print axioms paired_level_budget

end
end HalfCuts
