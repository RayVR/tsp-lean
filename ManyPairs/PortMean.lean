import Prescribed.Charge
import ManyPairs.Spanning

/-!
# Mean charge on four ports

Parity restricts each row to zero, two, or four ports. Edge capacities then
bound the mean charge. A marked pair excludes the four-port case.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {E : Type} [DecidableEq E]

private theorem port_inter_sum {I : Type} [Fintype I] (X : I → Finset E) (S : Finset E) :
    (∑ i, (X i ∩ S).card) = ∑ e ∈ S, ∑ i, if e ∈ X i then 1 else 0 := by
  calc
    _ = ∑ i, ∑ e ∈ S, if e ∈ X i then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [inter_comm,← filter_mem_eq_inter,card_eq_sum_ones,sum_filter]
    _ = _ := by rw [sum_comm]

private theorem all_hit_bound {n degree four : ℕ} (hdegree : degree ≤ 8 * n)
    (hfour : degree = 2 * (3 * n) + 2 * four) : 2 * four ≤ 3 * n := by
  omega

private theorem empty_bound {n empty high : ℕ} (hdisjoint : empty + high ≤ 3 * n)
    (hhigh : high = 2 * n) : 3 * empty ≤ 3 * n := by
  omega

private theorem even_le_four {n : ℕ} (heven : Even n) (hle : n ≤ 4) :
    n = 0 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨k,hk⟩ := heven
  omega

private theorem le_two_cases {n : ℕ} (hle : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by
  omega

private theorem no_pair_rows {total odd pairs rhs : ℕ} (htotal : total = rhs)
    (hdecomp : total = odd + 2 * pairs) (hodd : odd = rhs) : pairs = 0 := by
  omega

/-- Four even ports have mean charge at most one when one edge has full high frequency. -/
theorem port_mean [Fintype E] {a q : ℕ} {X : Fin (3 * (a * q)) → Finset E} {U : Finset E}
    (hU : U.card = 4) (hev : ∀ i, Even (X i ∩ U).card)
    (hcap : ∀ e ∈ U, (∑ i, if e ∈ X i then 1 else 0) ≤ 2 * (a * q))
    (hex : ∃ e ∈ U, (∑ i, if e ∈ X i then 1 else 0) = 2 * (a * q))
    (hcase : (∀ i, (X i ∩ U).Nonempty) ∨
      (∃ M ⊆ U, M.card = 2 ∧
        (∑ i, if Odd (X i ∩ M).card then 1 else 0) =
          ∑ e ∈ M, (∑ i, if e ∈ X i then 1 else 0))) :
    (∑ i, portCharge (X i ∩ U).card) ≤ 3 * (a * q) := by
  let d (i : Fin (3 * (a * q))) := (X i ∩ U).card
  have hdle (i) : d i ≤ 4 :=
    (card_le_card inter_subset_right).trans_eq hU
  have hd (i) : d i = 0 ∨ d i = 2 ∨ d i = 4 := even_le_four (hev i) (hdle i)
  have hdegree : (∑ i, d i) ≤ 8 * (a * q) := by
    rw [port_inter_sum X U]
    calc
      _ ≤ ∑ _e ∈ U, 2 * (a * q) := sum_le_sum hcap
      _ = 8 * (a * q) := by
        rw [sum_const,nsmul_eq_mul,hU]
        ring
  rcases hcase with hhit | hmark
  · have hdpos (i) : d i = 2 ∨ d i = 4 := by
      rcases hd i with hi | hi | hi
      · exact False.elim (by
          have := card_pos.mpr (hhit i)
          unfold d at hi
          rw [hi] at this
          exact (Nat.not_lt_zero _ this))
      exact Or.inl hi
      exact Or.inr hi
    have hfee : (∑ i, portCharge (d i)) =
        2 * (∑ i, if d i = 4 then 1 else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rcases hdpos i with hi | hi <;> simp [portCharge,hi]
    have hdegrees : (∑ i, d i) = 2 * (3 * (a * q)) +
        2 * (∑ i, if d i = 4 then 1 else 0) := by
      calc
        _ = ∑ i, (2 + 2 * (if d i = 4 then 1 else 0)) := by
          apply sum_congr rfl
          intro i _
          rcases hdpos i with hi | hi <;> simp [hi]
        _ = 2 * (3 * (a * q)) + 2 * (∑ i, if d i = 4 then 1 else 0) := by
          rw [sum_add_distrib,← mul_sum]
          simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    change (∑ i, portCharge (d i)) ≤ 3 * (a * q)
    rw [hfee]
    exact all_hit_bound hdegree hdegrees
  · obtain ⟨M,hMU,hM,hodd⟩ := hmark
    let m (i : Fin (3 * (a * q))) := (X i ∩ M).card
    have hmle (i) : m i ≤ 2 :=
      (card_le_card inter_subset_right).trans_eq hM
    have hmdecomp (i) : m i = (if Odd (m i) then 1 else 0) +
        2 * (if m i = 2 then 1 else 0) := by
      have := hmle i
      have hc : m i = 0 ∨ m i = 1 ∨ m i = 2 := le_two_cases this
      rcases hc with h | h | h <;> simp [h,Nat.odd_iff]
    have hm2sum : (∑ i, if m i = 2 then 1 else 0) = 0 := by
      have hmcount : (∑ i, m i) =
          ∑ e ∈ M, ∑ i, if e ∈ X i then 1 else 0 := port_inter_sum X M
      have hdecomp : (∑ i, m i) =
          (∑ i, if Odd (m i) then 1 else 0) +
            2 * (∑ i, if m i = 2 then 1 else 0) := by
        calc
          _ = ∑ i, ((if Odd (m i) then 1 else 0) +
              2 * (if m i = 2 then 1 else 0)) :=
            sum_congr rfl fun i _ => hmdecomp i
          _ = _ := by rw [sum_add_distrib,← mul_sum]
      change (∑ i, if Odd (m i) then 1 else 0) = _ at hodd
      exact no_pair_rows hmcount hdecomp hodd
    have hmnot (i) : m i ≠ 2 := by
      intro hi
      have hle := single_le_sum (s := (univ : Finset (Fin (3 * (a * q)))))
        (f := fun j => if m j = 2 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)
      simp [hi,hm2sum] at hle
    have hd4 (i) : d i ≠ 4 := by
      intro hi
      change (X i ∩ U).card = 4 at hi
      have heq : X i ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by rw [hU,hi])
      have hsub : M ⊆ X i := by
        intro e he
        have : e ∈ X i ∩ U := heq.symm ▸ hMU he
        exact (mem_inter.mp this).1
      have hmfull : X i ∩ M = M := inter_eq_right.mpr hsub
      exact hmnot i (by unfold m; rw [hmfull,hM])
    have hd02 (i) : d i = 0 ∨ d i = 2 := by
      rcases hd i with hi | hi | hi
      · exact Or.inl hi
      · exact Or.inr hi
      exact False.elim (hd4 i hi)
    have hfee : (∑ i, portCharge (d i)) =
        3 * (∑ i, if d i = 0 then 1 else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rcases hd02 i with hi | hi <;> simp [portCharge,hi]
    obtain ⟨e,heU,hefreq⟩ := hex
    have hdisjoint : (∑ i, if d i = 0 then 1 else 0) +
        (∑ i, if e ∈ X i then 1 else 0) ≤ 3 * (a * q) := by
      calc
        _ = ∑ i, ((if d i = 0 then 1 else 0) + if e ∈ X i then 1 else 0) := by
          rw [sum_add_distrib]
        _ ≤ ∑ _i : Fin (3 * (a * q)), 1 := by
          apply sum_le_sum
          intro i _
          by_cases hzero : d i = 0
          · have hne : e ∉ X i := by
              intro heX
              have hpos : 0 < (X i ∩ U).card := card_pos.mpr
                ⟨e,mem_inter.mpr ⟨heX,heU⟩⟩
              unfold d at hzero
              omega
            simp [hzero,hne]
          by_cases heX : e ∈ X i <;> simp [hzero,heX]
        _ = _ := by simp
    change (∑ i, portCharge (d i)) ≤ 3 * (a * q)
    rw [hfee]
    exact empty_bound hdisjoint hefreq

#print axioms port_mean

end
end RailBridge.Paired
