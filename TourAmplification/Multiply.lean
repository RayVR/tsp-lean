import TourAmplification.Metric
import TourAmplification.Parity
import TourAmplification.Series

/-!
# A metric instance from a chain of any positive length

The link price can be positive. Each open passage then pays once,
and each closed passage pays at least twice.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section
open RailBridge PairMeanCost FractionalCuts CutObjectives TSPRealTours

variable {V E : Type} [Fintype E]
    {g : E → V × V} {s t : V} {x w : E → ℝ} {d : ℕ} {L A B D : ℝ}
variable [Fintype V] {C : ℝ}

theorem Segment.chain (hg : Segment d g x w s t L A B D) (hd : Even d)
    (hc : 0 ≤ C) (hb : 2*C ≤ D) (k : ℕ) (hk : 0 < k) :
    ∃ (U F : Type) (_ : Fintype U) (_ : Fintype F)
      (a : F → U × U) (y z : F → ℝ) (u v : U),
      Fintype.card U = k * Fintype.card V ∧
      Segment d a y z u v (k*(L+C)-C) (k*(A+2*C)-2*C) (k*(B+C)-C) D := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      exact ⟨V,E,inferInstance,inferInstance,g,x,w,s,t,by simp,by simpa using hg⟩
    obtain ⟨U,F,fU,fF,a,y,z,u,v,hn,ha⟩ := ih (by omega)
    refine ⟨U ⊕ V,F ⊕ E ⊕ Unit,inferInstance,inferInstance,
      join a g v s,extend y x 1,extend z w C,.inl u,.inr t,?_,?_⟩
    · rw [Fintype.card_sum, hn, Nat.succ_mul]
    · rw [Nat.cast_succ,
        show (↑k + 1) * (L+C) - C = (k*(L+C)-C) + L + C by ring,
        show (↑k + 1) * (A+2*C) - 2*C = (k*(A+2*C)-2*C) + A + 2*C by ring,
        show (↑k + 1) * (B+C) - C = (k*(B+C)-C) + B + C by ring]
      exact ha.series hg hd hc hb

/-- A lower bound on tours and an upper bound on the subtour value.
Both bounds apply to the same metric and the same prescribed start. -/
def Realizes (d N : ℕ) (L G : ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (r : U) (c y : U → U → ℝ),
    Fintype.card U = N ∧ SubtourFeasible y ∧ NatScaled d y ∧ objective c y ≤ L ∧
    (∀ i j, c i j = c j i) ∧ (∀ i, c i i = 0) ∧ (∀ i j, 0 ≤ c i j) ∧
    (∀ i j k, c i k ≤ c i j + c j k) ∧
    ∀ l, IsTour r l → G ≤ pathCost c r l r

theorem Segment.multiply (hg : Segment d g x w s t L A B D) (hd : Even d)
    (hc : 0 ≤ C) (hb : 2*C ≤ D) (k : ℕ) (hk : 0 < k) :
    Realizes d (3*(k*Fintype.card V)+2) (3*(k*(L+C)-C))
      (k*(A+2*C)-2*C-D + 2 * min (k*(A+2*C)-2*C-D) (k*(B+C)-C)) := by
  classical
  obtain ⟨U,F,fU,fF,a,y,z,u,v,hn,ha⟩ := hg.chain hd hc hb k hk
  let W := Fin 3 × U ⊕ Bool
  have hW : Fintype.card W = 3*(k*Fintype.card V)+2 := by
    simp [W,hn]
  let r : W := .inr false
  haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c,b,hh⟩ := (ha.toData.parallel u v).metric ha.cuts_parallel r
    (fun _ => ha.parallel_lower)
  exact ⟨W,_,_,r,c,b,hW,hh⟩

/-- Any universal circuit bound controls the sum of the closed price
and twice the open price. Only the chosen denominator enters the premise. -/
theorem Segment.joint (hg : Segment d g x w s t L A B D) (hd : Even d)
    (hc : 0 ≤ C) (hb : 2*C ≤ D) (hba : B ≤ A + C)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ (U : Type) [Fintype U] [DecidableEq U], 3 ≤ Fintype.card U →
      ∀ (r : U) (y : U → U → ℝ), SubtourFeasible y → NatScaled d y →
      ∀ c : U → U → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c y) :
    A + 2*B + 4*C ≤ 3*ρ*(L+C) := by
  by_contra! hn
  obtain ⟨k,hk⟩ := exists_nat_gt ((3*D + 6*C)/(A+2*B+4*C-3*ρ*(L+C)))
  have hp : 0 < A+2*B+4*C-3*ρ*(L+C) := sub_pos.mpr hn
  rw [div_lt_iff₀ hp] at hk
  have hk' : 0 < k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.cast_zero,zero_mul] at hk
    linarith
  obtain ⟨U,fU,de,r,c,y,hu,hy,hs,hl,hcs,hcz,hcn,hct,hg'⟩ := hg.multiply hd hc hb k hk'
  have hn' : 3 ≤ Fintype.card U := by
    haveI : Nonempty V := ⟨s⟩
    have := Nat.mul_pos hk' (Fintype.card_pos (α := V))
    omega
  obtain ⟨l,hm,hw⟩ := h U hn' r y hy hs c hcs hcz hcn hct
  have hc' := (hg' l hm).trans (hw.trans (mul_le_mul_of_nonneg_left hl hρ))
  have hlo : k * (B+C) - C - D - C ≤
      min (k*(A+2*C)-2*C-D) (k*(B+C)-C) := by
    refine le_min ?_ (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hba (Nat.cast_nonneg (α := ℝ) k)]
  linarith only [hk,hc',hlo,mul_nonneg hρ hc]

#print axioms Segment.multiply
#print axioms Segment.joint

end
end TourAmplification
