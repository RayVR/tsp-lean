import PairPayment
import OddLeaves

/-!
# An error bound for the marked cells and the other labels
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {A B : Finset V} {L R K : Multiset (Finset V)} {q : V → ℕ}
    {k : ℕ} {H : Finset V} {r : V} {z : ℝ} {X : Finset V}

private theorem send_total (hu : TripleWeights U) (hK : ∀ S ∈ K, large S) :
    weigh U (fun a b c => (K.map fun S => sends S a b c).sum) ≤
      2 * K.card + (K.map (tipSlack U)).sum := by
  induction K using Multiset.induction_on with
  | empty =>
    change weigh U 0 ≤ _
    simp
  | cons S K ih =>
    have he : (fun a b c => ((S ::ₘ K).map fun T => sends T a b c).sum) =
        sends S + (fun a b c => (K.map fun T => sends T a b c).sum) := by
      funext a b c
      simp
    rw [he,map_add,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      Multiset.map_cons,Multiset.sum_cons]
    linarith [ih (fun T h => hK T (by simp [h])),
      sends_le_two_add_tipSlack hu (hK S (by simp))]

private theorem marked_majority_count (hu : TripleWeights U) (ha : large A) (X : Finset V) :
    2 * ((X ∩ A).card : ℝ) ≤ 2 * weigh U (markedMajority A X) + tipSlack U A :=
  subset_majority_bound hu ha (show X ∩ A ⊆ A from inter_subset_right)

theorem pair_budget (hu : TripleWeights U)
    (hk : 0 < k) (hke : Even k)
    (hD : ∀ i j, lengthSum L i j = across A i j + across B i j + lengthSum R i j)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hab : Disjoint A B) (hev : ∀ i ∈ A ∪ B, Even (q i))
    (hA : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0)
    (hB : ∀ i ∈ B, ∀ j ∈ B, lengthSum L i j = 0)
    (hr : ∀ S ∈ R, r ∉ S)
    (ho : OrientedParity r (extendLeaves q A B) R K z)
    (hlen : ∀ i j, lengthSum K i j = lengthSum R i j)
    (hX : ∀ i ∈ X, Even (q i) ∧ ¬ k ∣ q i)
    (hH : ∀ i ∈ H, i ∉ A ∪ B ∧ Even (q i) ∧ ¬ k ∣ q i)
    (ha : large A) (hb : large B) (hK : ∀ S ∈ K, large S)
    (hsize : L.card = K.card + 2) :
    leafOddMass q + 2 * ((X ∩ A).card : ℝ) + 2 * ((X ∩ B).card : ℝ) +
      (3 * H.card - weigh U (contained H)) ≤
      weigh U (triError k q (lengthSum L)) + totalSpare U L +
        2 * (if H = ∅ then 0 else (K.card : ℝ)) := by
  let J := if H = ∅ then (0 : Multiset (Finset V)) else K
  have hcharge : weigh U ((2:ℝ) • markedMajority A X + (2:ℝ) • markedMajority B X +
        ((fun a b c => (hits H a b c : ℝ)) - contained H) +
        oddCharge r (extendLeaves q A B) R) ≤
      weigh U (triError k q (lengthSum L) + major A + major B +
        (fun a b c => (J.map fun S => sends S a b c).sum)) := by
    apply weigh_le hu
    exact pair_payment hk hke hD he hab hev hA hB hr ho hlen hX hH
  simp only [map_add,map_sub,map_smul,smul_eq_mul,weigh_hits hu] at hcharge
  have hsend : weigh U (fun a b c => (J.map fun S => sends S a b c).sum) ≤
      2 * (if H = ∅ then 0 else (K.card : ℝ)) + (K.map (tipSlack U)).sum := by
    by_cases h0 : H = ∅
    · rw [if_pos h0,show J = 0 from if_pos h0]
      change weigh U 0 ≤ _
      rw [map_zero,mul_zero,zero_add]
      apply Multiset.sum_nonneg
      intro t ht
      obtain ⟨S,hS,rfl⟩ := Multiset.mem_map.mp ht
      exact tipSlack_nonneg hu (hK S hS)
    rw [if_neg h0,show J = K from if_neg h0]
    exact send_total hu hK
  have hs : totalSpare U L = spare U A + spare U B + totalSpare U K := by
    have hi := totalSpare_price hu (A ::ₘ B ::ₘ K)
    have heq : lengthSum (A ::ₘ B ::ₘ K) = lengthSum L := by
      funext i j
      rw [lengthSum_cons,lengthSum_cons,hlen,hD,add_assoc]
    have hcard : (A ::ₘ B ::ₘ K).card = L.card := by simp; omega
    rw [heq,hcard] at hi
    have hsame : totalSpare U L = totalSpare U (A ::ₘ B ::ₘ K) := by
      linarith [totalSpare_price hu L]
    rw [hsame]
    simp [totalSpare,add_assoc]
  have hid := oriented_accounting hu r _ R K z ho
  rw [extendLeaves_mass q hab hev] at hid
  have h1 := marked_majority_count hu ha X
  have h2 := marked_majority_count hu hb X
  unfold tipSlack at h1 h2
  linarith only [hcharge,hsend,hs,hid,h1,h2]

#print axioms pair_budget
end
end HalfCuts
