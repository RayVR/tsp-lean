import PoleBalance

/-!
# A necessary amount of state four on the octahedron

Take two opposite vertices as poles. The other four vertices give an equatorial square.
At each pole label its two opposite pairs by sets of ports.
One pole has law B or C. The other has law A.
The sum of state-four probabilities on the square has lower bound one third.
-/
namespace CutParityLaw

open Finset

noncomputable section

def poleOrder (d : Fin 3) : Equiv.Perm (Fin 4) :=
  ![Equiv.refl _, Equiv.swap 2 3, Equiv.swap 1 3] d

def leg (p : Pattern) (d : Fin 3) (i : Fin 4) : ℝ :=
  (parity p (poleOrder d i)).toNat

theorem pole_imbalance (p : Pattern) (d : Fin 3) :
    imbalance p d = leg p d 0 + leg p d 3 - (leg p d 1 + leg p d 2) := by
  have ha : ∀ (d : Fin 3) (i : Fin 4),
      baseBit d.castSucc (poleOrder d i) = baseBit 0 i := by decide
  unfold imbalance
  rw [← Equiv.sum_comp (poleOrder d)]
  simp +decide [Fin.sum_univ_four,ha,leg,show baseBit 0 0 = true by decide,
    show baseBit 0 1 = false by decide,show baseBit 0 2 = false by decide,
    show baseBit 0 3 = true by decide]
  ring

/-- Equator edges in cyclic order are 01, 13, 32 and 20. -/
def equator (b : Fin 4 → Bool) : Fin 4 → ℝ :=
  ![((b 0).toNat : ℝ) + (b 3).toNat, ((b 0).toNat : ℝ) + (b 1).toNat,
    ((b 2).toNat : ℝ) + (b 3).toNat, ((b 1).toNat : ℝ) + (b 2).toNat]

theorem octahedron_bound {Ω : Type} [Fintype Ω] {μ : Ω → ℝ}
    {p q : Ω → Pattern} {k : Fin 3} (hk : k ≠ 0)
    (hp : Projects μ p (corner k)) (hq : Projects μ q (corner 0)) (hn : ∀ x, 0 ≤ μ x)
    {t : Ω → Fin 4 → Pattern} {w : Fin 4 → Fin 4 → Bool → ℝ}
    (hw : ∀ i, Projects μ (fun x => t x i) (w i))
    (d a : Fin 3) (b : Ω → Fin 4 → Bool)
    (hb : ∀ x i, oddDegree (t x i) = leg (p x) d i + leg (q x) a i + equator (b x) i) :
    1 / 3 ≤ ∑ i, stateMass (w i) 3 := by
  have hm : |stateMass (corner k) d.castSucc - stateMass (corner 0) a.castSucc| =
      1 / 3 := by
    fin_cases k <;> fin_cases d <;> fin_cases a <;>
      simp +decide [stateMass,corner,Fintype.sum_bool] at hk ⊢ <;> norm_num
  rw [← hm]
  apply pole_balance hp hq hn hw d a (baseBit 0)
  intro x
  rw [pole_imbalance,pole_imbalance,Fin.sum_univ_four]
  simp +decide [hb,baseBit,equator]
  ring

#print axioms octahedron_bound

end
end CutParityLaw
