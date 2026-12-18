import PairedTips
import ChargedTips

/-!
# Residues of terminal labels for a strict price bound
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {q : V → ℕ} {D : V → V → ℕ} {A B C : Finset V} {P : Multiset (Finset V)}

theorem terminal_neutral {k : ℕ} (hu : TripleWeights U) (hk : 3 ≤ k)
    (hs : ∀ i j, D i j = D j i) (he : ∀ i j, Even (D i j + q i + q j))
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hp : ∀ S ∈ P, large S)
    (ht : ∀ S ∈ P, (A ⊆ S ∨ Disjoint A S) ∧
      (B ⊆ S ∨ Disjoint B S) ∧ (C ⊆ S ∨ Disjoint C S))
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b + lengthSum P a b)
    (hf : weigh U (triError k q D) + spare U A + spare U B + spare U C +
      totalSpare U P + (P.card : ℝ) < 3) :
    ∀ i ∈ A, k ∣ q i := by
  by_contra hna
  have hd' (i j : V) : D i j =
      across B i j + across C i j + across A i j + lengthSum P i j := by rw [hd]; omega
  have hd'' (i j : V) : D i j =
      across C i j + across A i j + across B i j + lengthSum P i j := by rw [hd]; omega
  have h1 := end_region hab hac (fun S h => (ht S h).1) hd
  have h2 := end_region hbc hab.symm (fun S h => (ht S h).2.1) hd'
  have h3 := end_region hac.symm hbc.symm (fun S h => (ht S h).2.2) hd''
  have hp1 := spare_nonneg hu hb
  have hp2 := spare_nonneg hu hc
  have hp3 := totalSpare_nonneg hu P hp
  have hp4 := Nat.cast_nonneg (α := ℝ) P.card
  have hz : P = 0 := by
    have hh := charged_tip hu (by omega : 0 < k) q D hs he A ha h1 hna
    have hv : (P.card : ℝ) < 1 := by linarith
    have hc : P.card < 1 := by exact_mod_cast hv
    exact Multiset.card_eq_zero.mp (by omega)
  have hnb : ∀ i ∈ B, k ∣ q i := by
    by_contra hnb
    linarith [charged_tips hu (by omega : 0 < k) q D hs he A B ha hb hab h1 h2 hna hnb]
  have hnc : ∀ i ∈ C, k ∣ q i := by
    by_contra hnc
    linarith [charged_tips hu (by omega : 0 < k) q D hs he A C ha hc hac h1 h3 hna hnc]
  have h := paired_bound hu hk hs he hb hc ha hbc hab.symm hac.symm hnb hnc hp
    (by simp [hz]) hd'
  linarith

theorem separate_bound {k : ℕ} (hu : TripleWeights U) (hk : 3 ≤ k)
    (hdiam : ∀ i j, D i j + k ≤ 7) (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (ha : large A) (hb : large B) (hc : large C)
    (hna : ∀ i ∈ A, k ∣ q i) (hnb : ∀ i ∈ B, k ∣ q i)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b + lengthSum P a b)
    (hp : ∃ S T : Finset V, large S ∧ large T ∧ A ⊆ S ∧ B ⊆ T ∧ Disjoint S T ∧
      Disjoint S C ∧ Disjoint T C ∧ P.card = 2 ∧
      ∀ a b, lengthSum P a b = across S a b + across T a b) :
    3 ≤ weigh U (triError k q D) + spare U A + spare U B + spare U C +
      totalSpare U P + (P.card : ℝ) := by
  obtain ⟨R,T,hr,ht,har,hbt,hrt,hrc,htc,hm,hmt⟩ := hp
  have hthree : k = 3 := by
    obtain ⟨a,hau⟩ := ha.proper.1
    obtain ⟨b,hbu⟩ := hb.proper.1
    have har' := har hau
    have hbt' := hbt hbu
    have han := disjoint_left.mp hrt har'
    have hbn := disjoint_left.mp hrt.symm hbt'
    have hab : b ∉ A := fun h => hbn (har h)
    have hba : a ∉ B := fun h => han (hbt h)
    have hd' := hdiam a b
    simp [hd,hmt,across,hau,hbu,har',hbt',hab,hba,han,hbn,
      disjoint_left.mp hrc har',disjoint_left.mp htc hbt'] at hd'
    omega
  subst k
  have h := five_cuts hu he hs ha hb hc hr ht har hbt hrt hrc htc hna hnb
    (by intro i j; rw [hd,hmt]; omega)
  have hp' : totalSpare U P = totalSpare U (R ::ₘ T ::ₘ 0) :=
    totalSpare_eq hu (by simp [hm]) (by intro a b; rw [hmt]; simp [lengthSum])
  rw [hp',hm]
  simp only [totalSpare,Multiset.map_cons,Multiset.sum_cons,
    Multiset.map_zero,Multiset.sum_zero,Nat.cast_ofNat]
  linarith

#print axioms terminal_neutral
#print axioms separate_bound
end
end HalfCuts
