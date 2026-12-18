import SplitPrices
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Interval

/-!
# Nested cuts along a split diameter

The oriented cuts along a diameter give a nested chain.
The pairwise diameter of an initial shore is at most two times its index.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def toward (u : V) (S : Finset V) : Finset V :=
  if u ∈ S then S else Sᶜ

private theorem toward_left {u v : V} {S : Finset V} (hS : across S u v = 1) :
    u ∈ toward u S ∧ v ∉ toward u S := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [toward, across, hu, hv] at hS ⊢

private theorem across_toward (u : V) (S : Finset V) (a b : V) :
    across (toward u S) a b = across S a b := by
  by_cases hu : u ∈ S
  · simp [toward, hu]
  · simp [toward, hu, across_compl]

private theorem toward_comparable {L : Multiset (Finset V)}
    (hlam : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    {u v : V} {S T : Finset V} (hSL : S ∈ L) (hTL : T ∈ L)
    (hS : across S u v = 1) (hT : across T u v = 1) :
    toward u S ⊆ toward u T ∨ toward u T ⊆ toward u S := by
  have hSu : u ∈ toward u S ∧ v ∉ toward u S := toward_left hS
  have hTu : u ∈ toward u T ∧ v ∉ toward u T := toward_left hT
  rcases hlam S hSL T hTL with hdisj | hST | hTS
  · by_cases huS : u ∈ S
    · have huT : u ∉ T := fun huT => Finset.disjoint_left.mp hdisj huS huT
      left
      intro x hx
      have hxS : x ∈ S := by simpa [toward, huS] using hx
      have hxT : x ∉ T := fun hxT => Finset.disjoint_left.mp hdisj hxS hxT
      simpa [toward, huT]
    · have huT : u ∈ T := by
        by_contra huT
        have hvS : v ∈ S := by
          by_cases hv : v ∈ S
          · exact hv
          · simp [across, huS, hv] at hS
        have hvT : v ∈ T := by
          by_cases hv : v ∈ T
          · exact hv
          · simp [across, huT, hv] at hT
        exact Finset.disjoint_left.mp hdisj hvS hvT
      right
      intro x hx
      have hxT : x ∈ T := by simpa [toward, huT] using hx
      have hxS : x ∉ S := fun hxS => Finset.disjoint_left.mp hdisj hxS hxT
      simpa [toward, huS]
  · by_cases huS : u ∈ S
    · have huT : u ∈ T := hST huS
      left
      simpa [toward, huS, huT] using hST
    · have hvS : v ∈ S := by
        by_cases hv : v ∈ S
        · exact hv
        · simp [across, huS, hv] at hS
      have hvT : v ∈ T := hST hvS
      have huT : u ∉ T := by
        intro huT
        simp [across, huT, hvT] at hT
      right
      intro x hx
      have hxT : x ∉ T := by simpa [toward, huT] using hx
      have hxS : x ∉ S := fun hxS => hxT (hST hxS)
      simpa [toward, huS]
  · by_cases huT : u ∈ T
    · have huS : u ∈ S := hTS huT
      right
      simpa [toward, huS, huT] using hTS
    · have hvT : v ∈ T := by
        by_cases hv : v ∈ T
        · exact hv
        · simp [across, huT, hv] at hT
      have hvS : v ∈ S := hTS hvT
      have huS : u ∉ S := by
        intro huS
        simp [across, huS, hvS] at hS
      left
      intro x hx
      have hxS : x ∉ S := by simpa [toward, huS] using hx
      have hxT : x ∉ T := fun hxT => hxS (hTS hxT)
      simpa [toward, huT]

omit [Fintype V] in
private theorem separating_card (L : Multiset (Finset V)) (u v : V) :
    (L.filter fun S => across S u v = 1).card = lengthSum L u v := by
  induction L using Multiset.induction_on with
  | empty => simp [lengthSum]
  | cons S L ih =>
      rw [lengthSum_cons]
      by_cases h : across S u v = 1
      · simp [h, ih, Nat.add_comm]
      · have hz : across S u v = 0 := by
          have hle : across S u v ≤ 1 := by
            unfold across
            split <;> simp
          omega
        simp [h, hz, ih]

omit [Fintype V] in
private theorem across_three (S : Finset V) (a b c : V) :
    across S a c + across S b c = across S a b +
      2 * (if across S a c = 1 ∧ across S b c = 1 then 1 else 0) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    simp [across, ha, hb, hc]

omit [Fintype V] in
private theorem three_point_identity (L : Multiset (Finset V)) (a b c : V) :
    lengthSum L a c + lengthSum L b c = lengthSum L a b +
      2 * (L.filter fun S => across S a c = 1 ∧ across S b c = 1).card := by
  induction L using Multiset.induction_on with
  | empty => simp [lengthSum]
  | cons S L ih =>
      rw [lengthSum_cons, lengthSum_cons, lengthSum_cons]
      rw [Multiset.filter_cons]
      have hs := across_three S a b c
      by_cases h : across S a c = 1 ∧ across S b c = 1
      · rw [if_pos h, Multiset.card_add, Multiset.card_singleton]
        simp only [if_pos h] at hs
        omega
      · rw [if_neg h]
        simp only [Multiset.card_add, Multiset.card_zero, zero_add]
        simp only [if_neg h] at hs
        omega

theorem root_tail (L : Multiset (Finset V))
    (hlam : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (u v : V) (H : ℕ) (hcap : ∀ a b, lengthSum L a b ≤ H) :
    ∃ S A : ℕ → Finset V,
      (Multiset.range (lengthSum L u v)).map S ≤ L ∧
      (∀ h < lengthSum L u v,
        S h ∈ L ∧ across (S h) u v = 1 ∧
          A h = (if u ∈ S h then S h else (S h)ᶜ) ∧ u ∈ A h ∧ v ∉ A h) ∧
      (∀ h h', h ≤ h' → h' < lengthSum L u v → A h ⊆ A h') ∧
      (∀ h < lengthSum L u v, ∀ w ∈ A h,
        lengthSum L u w ≤ 2 * h + (H - lengthSum L u v)) ∧
      (∀ h < lengthSum L u v, ∀ w ∈ A h, ∀ z ∈ A h,
        lengthSum L w z ≤ 2 * h + 2 * (H - lengthSum L u v)) ∧
      ∀ h < lengthSum L u v, ∀ w ∉ A h, ∀ z ∉ A h,
        lengthSum L w z ≤
          2 * (lengthSum L u v - 1 - h) + 2 * (H - lengthSum L u v) := by
  classical
  let d := lengthSum L u v
  have hdH : d ≤ H := hcap u v
  let P := L.filter fun T => across T u v = 1
  let r : Finset V → Finset V → Prop := fun B C => (toward u B).card ≤ (toward u C).card
  let l := P.toList.mergeSort (r · ·)
  have hrtrans : ∀ a b c, r a b → r b c → r a c := by
    intro a b c hab hbc
    exact hab.trans hbc
  have hrtotal : ∀ a b, r a b ∨ r b a := by
    intro a b
    exact Nat.le_total _ _
  letI : IsTrans (Finset V) r := ⟨hrtrans⟩
  letI : IsTotal (Finset V) r := ⟨hrtotal⟩
  have hsorted : l.Sorted r := by
    exact List.sorted_mergeSort' r P.toList
  have hlperm : l.Perm P.toList := by
    exact List.mergeSort_perm _ _
  have hlcoe : (l : Multiset (Finset V)) = P := by
    rw [← Multiset.coe_toList P]
    exact Multiset.coe_eq_coe.mpr hlperm
  have hPcard : P.card = d := by
    exact separating_card L u v
  have hllen : l.length = d := by
    have hc := congrArg Multiset.card hlcoe
    simpa [hPcard] using hc
  let S : ℕ → Finset V := fun h => if hh : h < d then l[h]'(hllen ▸ hh) else ∅
  let A : ℕ → Finset V := fun h => toward u (S h)
  have hSmem (h : ℕ) (hh : h < d) : S h ∈ P := by
    rw [← hlcoe]
    have : S h = l[h]'(hllen ▸ hh) := by simp [S, hh]
    rw [this]
    exact List.getElem_mem _
  have hSsep (h : ℕ) (hh : h < d) : across (S h) u v = 1 :=
    (Multiset.mem_filter.mp (hSmem h hh)).2
  have hSL (h : ℕ) (hh : h < d) : S h ∈ L :=
    Multiset.mem_of_le (Multiset.filter_le _ _) (hSmem h hh)
  have hmono (h h' : ℕ) (hh : h ≤ h') (hh' : h' < d) : A h ⊆ A h' := by
    by_cases heq : h = h'
    · subst h'
      exact Subset.rfl
    have hlt : h < h' := lt_of_le_of_ne hh heq
    have hh0 : h < d := hlt.trans hh'
    let i : Fin l.length := ⟨h, hllen ▸ hh0⟩
    let j : Fin l.length := ⟨h', hllen ▸ hh'⟩
    have hij : i < j := hlt
    have hcard : (toward u (S h)).card ≤ (toward u (S h')).card := by
      have hs := hsorted.rel_get_of_lt hij
      simpa [r, S, hh0, hh', i, j] using hs
    rcases toward_comparable hlam (hSL h hh0) (hSL h' hh')
        (hSsep h hh0) (hSsep h' hh') with hsub | hsub
    · simpa [A] using hsub
    · have he : toward u (S h') = toward u (S h) :=
        Finset.eq_of_subset_of_card_le hsub hcard
      change toward u (S h) ⊆ toward u (S h')
      rw [he]
  have hEnum : (Multiset.range d).map S ≤ L := by
    have hrange : (List.range d).map S = l := by
      apply List.ext_get
      · simp [hllen]
      · intro n hn₁ hn₂
        have hn : n < d := by simpa using hn₁
        simp [S, hn]
    rw [← Multiset.coe_range]
    change (((List.range d).map S : List (Finset V)) : Multiset (Finset V)) ≤ L
    rw [hrange, hlcoe]
    exact Multiset.filter_le _ _
  have htailCommon (h : ℕ) (hh : h < d) (w z : V)
      (hw : w ∈ A h) (hz : z ∈ A h) :
      d - h ≤ (L.filter fun T => across T w v = 1 ∧ across T z v = 1).card := by
    let I : Multiset ℕ := (Finset.Ico h d).val
    let Q : Multiset (Finset V) := I.map S
    have hI : I ≤ Multiset.range d := by
      change (Finset.Ico h d).val ≤ (Finset.range d).val
      rw [Finset.val_le_iff]
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hQL : Q ≤ L := (Multiset.map_le_map hI).trans hEnum
    have hQC : Q ≤ L.filter fun T => across T w v = 1 ∧ across T z v = 1 := by
      rw [Multiset.le_filter]
      refine ⟨hQL, ?_⟩
      intro T hT
      rcases Multiset.mem_map.mp hT with ⟨k, hk, rfl⟩
      have hkI : k ∈ Finset.Ico h d := by simpa [I] using hk
      have hk0 : h ≤ k := (Finset.mem_Ico.mp hkI).1
      have hkd : k < d := (Finset.mem_Ico.mp hkI).2
      have hwk : w ∈ A k := hmono h k hk0 hkd hw
      have hzk : z ∈ A k := hmono h k hk0 hkd hz
      have hvk : v ∉ toward u (S k) := (toward_left (hSsep k hkd)).2
      have hwk' : w ∈ toward u (S k) := by simpa [A] using hwk
      have hzk' : z ∈ toward u (S k) := by simpa [A] using hzk
      constructor
      · rw [← across_toward u (S k) w v]
        simp [across, hwk', hvk]
      · rw [← across_toward u (S k) z v]
        simp [across, hzk', hvk]
    have hc := Multiset.card_le_card hQC
    simpa [Q, I, Nat.card_Ico] using hc
  refine ⟨S, A, ?_, ?_, hmono, ?_, ?_, ?_⟩
  · exact hEnum
  · intro h hh
    have hsides := toward_left (hSsep h hh)
    exact ⟨hSL h hh, hSsep h hh, rfl, hsides.1, hsides.2⟩
  · intro h hh w hw
    have hu : u ∈ A h := by
      simpa [A] using (toward_left (hSsep h hh)).1
    have htail := htailCommon h hh u w hu hw
    have hthree := three_point_identity L u w v
    have hwv := hcap w v
    dsimp [d] at htail
    omega
  · intro h hh w hw z hz
    have htail := htailCommon h hh w z hw hz
    have hthree := three_point_identity L w z v
    have hwv := hcap w v
    have hzv := hcap z v
    dsimp [d] at htail
    omega
  · intro h hh w hw z hz
    let I : Multiset ℕ := (Finset.range (h + 1)).val
    let Q : Multiset (Finset V) := I.map S
    let C := L.filter fun T => across T w u = 1 ∧ across T z u = 1
    have hI : I ≤ Multiset.range d := by
      change (Finset.range (h + 1)).val ≤ (Finset.range d).val
      rw [Finset.val_le_iff]
      intro k hk
      have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_range.mpr (hkh.trans_lt hh)
    have hQL : Q ≤ L := (Multiset.map_le_map hI).trans hEnum
    have hQC : Q ≤ C := by
      rw [Multiset.le_filter]
      refine ⟨hQL, ?_⟩
      intro T hT
      rcases Multiset.mem_map.mp hT with ⟨k, hk, rfl⟩
      have hkh : k ≤ h := by
        have hk' : k = h ∨ k < h := by simpa [I] using hk
        omega
      have hkd : k < d := hkh.trans_lt hh
      have hsub : A k ⊆ A h := hmono k h hkh hh
      have hwk : w ∉ A k := fun hwk => hw (hsub hwk)
      have hzk : z ∉ A k := fun hzk => hz (hsub hzk)
      have huk : u ∈ toward u (S k) := (toward_left (hSsep k hkd)).1
      have hwk' : w ∉ toward u (S k) := by simpa [A] using hwk
      have hzk' : z ∉ toward u (S k) := by simpa [A] using hzk
      constructor
      · rw [← across_toward u (S k) w u]
        simp [across, hwk', huk]
      · rw [← across_toward u (S k) z u]
        simp [across, hzk', huk]
    have hhead : h + 1 ≤ C.card := by
      have hc := Multiset.card_le_card hQC
      simpa [Q, I] using hc
    have hthree := three_point_identity L w z u
    have hwu := hcap w u
    have hzu := hcap z u
    dsimp [C, d] at hhead
    omega

theorem diameter_tail (L : Multiset (Finset V))
    (hlam : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (u v : V) (hdiam : ∀ a b, lengthSum L a b ≤ lengthSum L u v) :
    ∃ S A : ℕ → Finset V,
      (Multiset.range (lengthSum L u v)).map S ≤ L ∧
      (∀ h < lengthSum L u v,
        S h ∈ L ∧ across (S h) u v = 1 ∧
          A h = (if u ∈ S h then S h else (S h)ᶜ) ∧ u ∈ A h ∧ v ∉ A h) ∧
      (∀ h h', h ≤ h' → h' < lengthSum L u v → A h ⊆ A h') ∧
      (∀ h < lengthSum L u v, ∀ w ∈ A h, ∀ z ∈ A h,
        lengthSum L w z ≤ 2 * h) ∧
      ∀ h < lengthSum L u v, ∀ w ∉ A h, ∀ z ∉ A h,
        lengthSum L w z ≤ 2 * (lengthSum L u v - 1 - h) := by
  obtain ⟨S, A, hEnum, hdata, hmono, _, hleft, hright⟩ :=
    root_tail L hlam u v (lengthSum L u v) hdiam
  refine ⟨S, A, hEnum, hdata, hmono, ?_, ?_⟩
  · intro h hh w hw z hz
    simpa using hleft h hh w hw z hz
  · intro h hh w hw z hz
    simpa using hright h hh w hw z hz

#print axioms root_tail
#print axioms diameter_tail

end

end HalfCuts
