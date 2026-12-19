import KFiveBoundary
import RootParityCoupling

/-!
# Attach four children to an existing distribution of boundary edges

The exterior can use double edges. Only the four parities enter the local rule.
The joint distribution keeps the full exterior law.
-/

namespace CutParityLaw.KFive

open Finset

noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {p : Ω → Pattern}
    {w : Fin 4 → Bool → ℝ}

/-- The child law in each order of its four slots, with the full exterior multiplicities. -/
theorem attach (hμ : ∀ x, 0 ≤ μ x) (hp : Projects μ p w)
    (hw : Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2 / 3)
    (a : Ω → Fin 4 → ℕ) (ha : ∀ x i, a x i % 2 = (parity (p x) i).toNat) :
    ∃ (I : Type) (_ : Fintype I) (ρ : Ω → I → ℝ) (m : I → Fin 4 → Fin 4 → ℕ),
      (∀ x y, 0 ≤ ρ x y) ∧ (∀ x, ∑ y, ρ x y = μ x) ∧
      (∀ y i j, m y i j = m y j i) ∧ (∀ y i, m y i i = 0) ∧
      (∀ y i j, m y i j ≤ 2) ∧
      (∀ y (f : Fin 4 → Bool), (∃ i j, f i ≠ f j) →
        ∃ i j, 0 < m y i j ∧ f i ≠ f j) ∧
      (∀ x y, 0 < ρ x y → ∀ i, Even (a x i + ∑ j, m y i j)) ∧
      (∀ i j, ∑ x, ∑ y, ρ x y * (m y i j : ℝ) ≤ 7 / 12) ∧
      ∀ i (e : Equiv.Perm (Fin 4)), ∃ t : I → Pattern,
        Projects (fun z : Ω × I => ρ z.1 z.2) (fun z => t z.2) (corner 0) ∧
        ∀ x y, 0 < ρ x y → ∀ j,
          (parity (t y) j).toNat = (if i = e j then a x i else m y i (e j)) % 2 := by
  classical
  obtain ⟨ν,q,m,hm,hu,ht⟩ := lift hw
  obtain ⟨ρ,hρ,hr,hc,hs⟩ := hp.coupling hμ hm.nonneg hm.root
  have he (x y) (hxy : 0 < ρ x y) : p x = q y := by
    by_contra hn
    exact hxy.ne' (hs x y hn)
  refine ⟨_,_,ρ,m,hρ,hr,hm.symm,hm.loopless,hm.limit,hm.conn,?_,?_,?_⟩
  · intro x y hxy i
    have hd := hm.even y i
    have hb := ha x i
    rw [he x y hxy] at hb
    rw [Nat.even_iff] at hd ⊢
    omega
  · intro i j
    rw [sum_comm]
    simp_rw [← sum_mul,hc]
    exact hm.cost i j
  intro i e
  obtain ⟨t,hp',ht'⟩ := hu.reorder ht i e
  refine ⟨t,?_,?_⟩
  · intro s b
    rw [Fintype.sum_prod_type,sum_comm,← hp' s b]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : t y = (s,b)
    · simpa [h] using hc y
    simp [h]
  intro x y hxy j
  rw [ht',child]
  by_cases h : i = e j
  · rw [if_pos h,if_pos h,ha,he x y hxy]
  rw [if_neg h,if_neg h]
  cases hd : m y i (e j) % 2 with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst k
    rfl

#print axioms attach

end
end CutParityLaw.KFive
