import CornerAverages

/-!
# Two poles and a bipartite middle

The two color classes have the same size. Each pole has two ports of each color.
Each internal edge contributes the same amount to the degree sums of the two classes.
Only a vertex with zero or four odd incidences can change the balance of the pole patterns.
-/
namespace CutParityLaw

open Finset

noncomputable section

/-- Signed difference in the number of odd bits on the two sides. -/
def imbalance (p : Pattern) (d : Fin 3) : ℝ :=
  ∑ i, if baseBit d.castSucc i then ((parity p i).toNat : ℝ)
    else -((parity p i).toNat : ℝ)

def oddDegree (p : Pattern) : ℝ := ∑ i, ((parity p i).toNat : ℝ)

theorem abs_imbalance (p : Pattern) (d : Fin 3) :
    |imbalance p d| = 2 * if p.1 = d.castSucc then 1 else 0 := by
  rcases p with ⟨s,b⟩
  fin_cases s <;> cases b <;> fin_cases d <;>
    simp +decide [imbalance,Fin.sum_univ_four,parity,stateBit,baseBit] <;> norm_num

theorem abs_odd_degree (p : Pattern) :
    |oddDegree p - 2| = 2 * if p.1 = 3 then 1 else 0 := by
  rcases p with ⟨s,b⟩
  fin_cases s <;> cases b <;> simp +decide [oddDegree,Fin.sum_univ_four,parity,stateBit,baseBit] <;> norm_num

variable {Ω I : Type} [Fintype Ω] [Fintype I] {μ : Ω → ℝ}

theorem Projects.state_mass {w : Fin 4 → Bool → ℝ} {p : Ω → Pattern}
    (hp : Projects μ p w) (s : Fin 4) :
    stateMass w s = ∑ x, μ x * (if (p x).1 = s then 1 else 0) := by
  rw [← hp.mean_eq (fun q => if q.1 = s then 1 else 0)]
  simp [mean,stateMass,Fintype.sum_prod_type,mul_ite]

/-- The difference between the two state masses gives a lower bound on the mass of state four. -/
theorem pole_balance {p q : Ω → Pattern} {u v : Fin 4 → Bool → ℝ}
    (hp : Projects μ p u) (hq : Projects μ q v) (hn : ∀ x, 0 ≤ μ x)
    {t : Ω → I → Pattern} {w : I → Fin 4 → Bool → ℝ}
    (hw : ∀ i, Projects μ (fun x => t x i) (w i))
    (d a : Fin 3) (color : I → Bool)
    (hb : ∀ x, imbalance (p x) d + imbalance (q x) a =
      ∑ i, if color i then oddDegree (t x i) - 2 else -(oddDegree (t x i) - 2)) :
    |stateMass u d.castSucc - stateMass v a.castSucc| ≤ ∑ i, stateMass (w i) 3 := by
  rw [hp.state_mass,hq.state_mass,← sum_sub_distrib]
  simp_rw [fun i => (hw i).state_mass]
  rw [sum_comm (s := (univ : Finset I))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hn x),← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hn x)
  have hh := abs_abs_sub_abs_le (imbalance (p x) d) (-imbalance (q x) a)
  rw [abs_neg,sub_neg_eq_add,hb x,abs_imbalance,abs_imbalance,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  refine hh.trans ((abs_sum_le_sum_abs _ _).trans ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  split
  · exact (abs_odd_degree _).le
  · rw [abs_neg]; exact (abs_odd_degree _).le

#print axioms pole_balance

end
end CutParityLaw
