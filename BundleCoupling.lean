import BundleRows
import CutParityObstruction
import CutParityTriangle

/-!
# Match the twelve rows to the exterior pairs

Repeat the exterior list twice. One common bit suffices at all
bundles. Each bundle then uses every local row equally often.
Only the odd ports of the exterior list enter the choice.
-/

namespace RailBridge.Bundle

open Finset CutParityLaw
noncomputable section

/-- Ports 0 and 1 are the exit and entrance of the first order.
Ports 2 and 3 play these roles for the second order. -/
def chooseRow (p : Pattern) (b : Bool) : Row :=
  if p.1 = 2 then (0,!p.2,b) else (if b then 2 else 1,p.2,if p.1 = 0 then !p.2 else p.2)

theorem choose_ports : ∀ (p : Pattern), p.1 ≠ 3 → ∀ b : Bool,
    finish (chooseRow p b) false = parity p 0 ∧
    start (chooseRow p b) false = parity p 1 ∧
    finish (chooseRow p b) true = parity p 2 ∧
    start (chooseRow p b) true = parity p 3 := by decide

variable {J : Type} [Fintype J] [Nonempty J] {t : J → Pattern}

private theorem pair_counts
    (h : Projects (fun _ => 1 / (Fintype.card J : ℝ)) t (corner 0)) (p : Pattern) :
    6 * (univ.filter fun j => t j = p).card = if p.1 = 3 then 0 else Fintype.card J := by
  rcases p with ⟨s,c⟩
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by positivity
  have he := h s c
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_eq_iff hJ] at he
  have hv : (6 : ℝ) * ((univ.filter fun j => t j = (s,c)).card : ℝ) =
      if s = 3 then 0 else (Fintype.card J : ℝ) := by
    rw [he,← mul_assoc]
    fin_cases s <;> simp +decide [corner]
  exact_mod_cast hv

theorem proper_pair (h : Projects (fun _ => 1 / (Fintype.card J : ℝ)) t (corner 0))
    (j : J) : (t j).1 ≠ 3 := by
  intro he
  have hp := pair_counts h (t j)
  rw [if_pos he] at hp
  have ht : 0 < (univ.filter fun x => t x = t j).card :=
    card_pos.mpr ⟨j,by simp⟩
  omega

private theorem enumerate (f : Row → ℕ) :
    (∑ p : Pattern, if p.1 = 3 then 0 else ∑ b, f (chooseRow p b)) = ∑ i, f i := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_four,Fin.sum_univ_three,Fintype.sum_bool]
  simp +decide [chooseRow]
  ac_rfl

/-- There is no independence assumption between different bundles. -/
theorem repeat_pairs (h : Projects (fun _ => 1 / (Fintype.card J : ℝ)) t (corner 0))
    (f : Row → ℕ) :
    6 * (∑ i : J × Bool, f (chooseRow (t i.1) i.2)) = Fintype.card J * ∑ i, f i := by
  let F (p : Pattern) := ∑ b, f (chooseRow p b)
  have he : (∑ j, F (t j)) = ∑ p : Pattern, (univ.filter fun j => t j = p).card * F p := by
    calc
      _ = ∑ j, ∑ p : Pattern, if t j = p then F p else 0 := by simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter,sum_const,smul_eq_mul]
  rw [Fintype.sum_prod_type]
  change 6 * ∑ j, F (t j) = _
  rw [he,← enumerate f,mul_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_assoc,pair_counts h]
  by_cases hp : p.1 = 3 <;> simp [hp,F]

#print axioms repeat_pairs

end
end RailBridge.Bundle
