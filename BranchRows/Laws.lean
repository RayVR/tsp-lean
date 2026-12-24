import BranchRows.Tables
import PriceEnvelope

/-!
# Signed vertex prices and the choice of a split
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

variable {R : Ink} {t : Bool} {v : Hub}

/-- The signed price of a pair depends on the number of equal colors. -/
private theorem ray_sum (he : ∀ m, Even (∑ j, (R.starBits t m v j).toNat)) (i : Fin 3) :
    (∑ m, pairRay i.succ (cutState (R.starBits t m v))) = 3 * (uses R t v i : ℝ) - 12 := by
  have eq (m : Menu) :
      pairRay i.succ (cutState (R.starBits t m v)) =
        3 * ((decide (stub t m v = R.bit m (cellAt v i))).toNat : ℝ) - 1 := by
    simp only [pairRay,stateDiff,← state_same _ (he m)]
    change 2 - 3 * (if stub t m v = R.bit m (cellAt v i) then 0 else 1) = _
    by_cases h : stub t m v = R.bit m (cellAt v i) <;> norm_num [h]
  simp_rw [eq]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, uses, tally_eq]
  norm_num [Menu, Fintype.card_prod]

/-- One split has a prescribed count. The others have lower bounds. -/
theorem priced_split {p : Fin 4 → ℝ} (hp : PriceBound p) :
    ∃ i : Fin 3, ∀ (R : Ink) (t : Bool) (v : Hub),
      (∀ m, Even (∑ j, (R.starBits t m v j).toNat)) →
      uses R t v i = 4 → (∀ j, 4 ≤ uses R t v j) →
      (∑ m, p (cutState (R.starBits t m v))) ≤ 0 := by
  obtain ⟨i,k,hi,hk,_,a,b,ha,hb,hu⟩ := price_bound_iff.mp hp
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
  refine ⟨i,?_⟩
  intro R t v he heq hge
  refine le_trans (sum_le_sum (fun m _ => hu (cutState (R.starBits t m v)))) ?_
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ray_sum he, ray_sum he, heq]
  have hl : (4 : ℝ) ≤ uses R t v k := by exact_mod_cast hge k
  have hm : 0 ≤ b * (3 * uses R t v k - (12 : ℝ)) :=
    mul_nonneg hb (by linarith)
  push_cast
  linarith

theorem omitted_sum {s : Fin 4}
    (h : ∀ j, roots R t v j = if j = s then 0 else 4) (p : Fin 4 → ℝ) :
    (∑ m, p (cutState (R.starBits t m v))) =
      4 * ∑ j, if j = s then 0 else p j := by
  let f (m : Menu) := cutState (R.starBits t m v)
  calc
    _ = ∑ m, ∑ j, ((decide (f m = j)).toNat : ℝ) * p j := by
      apply sum_congr rfl
      intro m _
      rw [sum_eq_single (f m)]
      · simp [f]
      · intro j _ hne
        simp [Ne.symm hne]
      · simp
    _ = ∑ j, (roots R t v j : ℝ) * p j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_mul,roots,tally_eq]
      push_cast
      rfl
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [h]
      split <;> norm_num

end
end RailBridge.Branch

/-!
# Local paths and prices for all root states
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

/-- The bounds used to join the blocks. An absent root requires internal paths. -/
structure BlockLaw (R : Ink) (t : Bool) (r : Option Hub) (s : Fin 4)
    (p : Hub → Fin 4 → ℝ) : Prop where
  even : ∀ m v, Even (∑ j, (R.starBits t m v j).toNat)
  through : r = none → Across R
  outside : ∀ u, r = some u → ToExterior R t u
  insideCap : ∀ e, tally (fun m => R.fix m e) ≤ 2
  linkCap : ∀ v, tally (fun m => R.leadFix m v) ≤ 2
  cost : ∀ v, some v ≠ r → (∑ m, p v (cutState (R.starBits t m v))) ≤ 0
  root : ∀ u, r = some u → ∀ z : Fin 4 → ℝ, (∑ m, z (cutState (R.starBits t m u))) =
    4 * ∑ j, if j = s then 0 else z j

theorem block_rows (t : Bool) (r : Option Hub) (s : Fin 4)
    (p : Hub → Fin 4 → ℝ) (hp : ∀ v, PriceBound (p v)) :
    ∃ R, BlockLaw R t r s p := by
  choose mark hmark using fun v => priced_split (hp v)
  let k := if r = none then 0 else s
  have has : Offers t r k := by
    cases r with
    | none => exact whole_offers t
    | some u => exact exterior_offers t u k
  obtain ⟨a,he,hp',hf,hl,hc⟩ := has mark
  refine ⟨decode a,he,?_,?_,hf,hl,?_,?_⟩
  · rintro rfl
    exact routes_across (t := t) fun m c => ⟨_, hp' m c⟩
  · rintro u rfl
    exact routes_exterior fun m c => ⟨_, hp' m c⟩
  · intro v hv
    specialize hc v
    rw [checkAt, if_neg hv] at hc
    exact hmark v _ _ _ (fun m => he m v) ((hc _).2 (Or.inl rfl)) (fun j => (hc j).1)
  · rintro u rfl z
    specialize hc u
    rw [checkAt,if_pos rfl] at hc
    exact omitted_sum hc z

#print axioms block_rows

end
end RailBridge.Branch
