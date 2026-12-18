import ArmBudget
import TreeMetric
import ValidHalfCuts
import SupportClosure

/-!
# Detour prices for rounded split distances

Remove the integer part of each leaf contribution.
The balance includes only the internal length and the leaf remainders.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives TSPRealTours
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

omit [Fintype V] in
theorem arm_detour {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (he : ∀ a b, Even (lengthSum L a b + q a + q b)) (a b c : V) :
    q a / k + armPrice k q (lengthSum L) b c ≤
      armPrice k q (lengthSum L) a b + armPrice k q (lengthSum L) a c := by
  let D := lengthSum L
  let C := armPrice k q D
  have hab := arm_total hk q D a b (he a b)
  have hac := arm_total hk q D a c (he a c)
  have hbc : D b c ≤ D a b + D a c := by
    dsimp [D]
    rw [length_symm L a b]
    exact lengthSum_triangle L b a c
  have hq := Nat.mul_div_le (q a) k
  have h : k * (q a / k) + (D b c + q b + q c) / 2 ≤ k * (C a b + C a c) := by
    rw [Nat.mul_add]
    simp only [mul_assoc] at hab hac
    dsimp only [C]
    omega
  have hle : q a / k ≤ C a b + C a c :=
    le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) h) hk
  change q a / k + C b c ≤ C a b + C a c
  rw [add_comm,← Nat.le_sub_iff_add_le hle]
  exact (ceilDiv_le_iff_le_mul hk).mpr (by rw [Nat.mul_sub]; omega)

omit [Fintype V] in
theorem arm_symmetric (k : ℕ) (L : Multiset (Finset V)) (q : V → ℕ) (a b : V) :
    armPrice k q (lengthSum L) a b = armPrice k q (lengthSum L) b a := by
  simp only [armPrice,length_symm L a b,add_right_comm _ (q a) (q b)]

theorem arm_tour_bound {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (hn : 3 ≤ Fintype.card V) {s : V} {l : List V} (ht : IsTour s l) :
    (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ) ≤
      pathCost (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) s l s := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y,hy,_,hcost⟩ := tour_point ht
  let C := armPrice k q (lengthSum L)
  obtain ⟨w,hw⟩ := pathCost_natCast C s l s
  have hpay := arm_payment hy hk q (lengthSum L) he
  rw [hcost (fun a b => (armPrice k q (lengthSum L) a b : ℝ))
    (fun a b => congrArg (Nat.cast : ℕ → ℝ) (arm_symmetric k L q a b)),hw] at hpay
  have hl := split_floor hy L hm
  rw [← split_value hy] at hl
  have hp : 2 * (L.card : ℝ) ≤
      objective (fun a b => ((armError k q (lengthSum L) a b + lengthSum L a b : ℕ) : ℝ)) y :=
    hl.trans (objective_mono hy (fun _ _ => Nat.cast_le.mpr (Nat.le_add_left _ _)))
  rw [hpay] at hp
  rw [hw]
  have hh : L.card + ∑ v, q v ≤ k * w := by
    have ht : (L.card : ℝ) + ∑ v, (q v : ℝ) ≤ (k : ℝ) * w := by linarith
    exact_mod_cast ht
  exact_mod_cast (ceilDiv_le_iff_le_mul hk).mpr hh

#print axioms arm_detour
#print axioms arm_tour_bound
end
end HalfCuts
