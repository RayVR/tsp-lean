import BranchRows.Checks
import PriceEnvelope

/-!
# Generic block-row price laws
-/

namespace RailBridge.Branch.Generic
open Finset Paired
open scoped Classical
noncomputable section

private theorem ray_sum {I : Type} [Fintype I] [DecidableEq I]
    {L : Layout I} {R : TableInk I} {v : Hub}
    (he : ∀ m, Even (∑ j, (R.starBits L m v j).toNat)) (i : Fin 3) :
    (∑ m, pairRay i.succ (cutState (R.starBits L m v))) =
      3 * (uses L R v i : ℝ) - 12 * L.scale := by
  have eq (m : I) :
      pairRay i.succ (cutState (R.starBits L m v)) =
        3 * ((decide (L.stub m v = R.bit m (cellAt v i))).toNat : ℝ) - 1 := by
    simp only [pairRay,stateDiff,← state_same _ (he m)]
    change 2 - 3 * (if L.stub m v = R.bit m (cellAt v i) then 0 else 1) = _
    by_cases h : L.stub m v = R.bit m (cellAt v i) <;> norm_num [h]
  simp_rw [eq]
  rw [sum_sub_distrib,← mul_sum,sum_const,uses,L.tally_eq]
  rw [card_univ,L.card_eq]
  push_cast
  ring

private theorem priced_split {I : Type} [Fintype I] [DecidableEq I]
    (L : Layout I) {p : Fin 4 → ℝ} (hp : PriceBound p) :
    ∃ i : Fin 3, ∀ (R : TableInk I) (v : Hub),
      (∀ m, Even (∑ j, (R.starBits L m v j).toNat)) →
      uses L R v i = 4 * L.scale →
      (∀ j, 4 * L.scale ≤ uses L R v j) →
      (∑ m, p (cutState (R.starBits L m v))) ≤ 0 := by
  obtain ⟨i,k,hi,hk,_,a,b,ha,hb,hu⟩ := price_bound_iff.mp hp
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
  refine ⟨i,?_⟩
  intro R v he heq hge
  refine le_trans (sum_le_sum (fun m _ => hu (cutState (R.starBits L m v)))) ?_
  rw [sum_sub_distrib,← mul_sum,← mul_sum,ray_sum he,ray_sum he,heq]
  have hl : (4 * L.scale : ℝ) ≤ uses L R v k := by exact_mod_cast hge k
  have hm : 0 ≤ b * (3 * uses L R v k - 12 * L.scale) :=
    mul_nonneg hb (by linarith)
  push_cast
  nlinarith [ha]

private theorem omitted_sum {I : Type} [Fintype I] [DecidableEq I]
    {L : Layout I} {R : TableInk I} {v : Hub} {s : Fin 4}
    (h : ∀ j, roots L R v j = if j = s then 0 else 4 * L.scale)
    (p : Fin 4 → ℝ) :
    (∑ m, p (cutState (R.starBits L m v))) =
      (4 * L.scale) * ∑ j, if j = s then 0 else p j := by
  let f (m : I) := cutState (R.starBits L m v)
  calc
    _ = ∑ m, ∑ j, ((decide (f m = j)).toNat : ℝ) * p j := by
      apply sum_congr rfl
      intro m _
      rw [sum_eq_single (f m)]
      · simp [f]
      · intro j _ hne
        simp [Ne.symm hne]
      · simp
    _ = ∑ j, (roots L R v j : ℝ) * p j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_mul,roots,L.tally_eq]
      push_cast
      rfl
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [h]
      split <;> norm_num

/-- The checked rows give local connectivity and price laws. -/
structure BlockLaw {I : Type} [Fintype I] [DecidableEq I]
    (L : Layout I) (R : TableInk I) (r : Option Hub) (s : Fin 4)
    (p : Hub → Fin 4 → ℝ) : Prop where
  even : ∀ m v, Even (∑ j, (R.starBits L m v j).toNat)
  through : r = none → Across L R
  outside : ∀ u, r = some u → ToExterior L R u
  insideCap : ∀ e, L.tally (fun m => R.fix m e) ≤ 2 * L.scale
  linkCap : ∀ v, L.tally (fun m => R.leadFix m v) ≤ 2 * L.scale
  cost : ∀ v, some v ≠ r → (∑ m, p v (cutState (R.starBits L m v))) ≤ 0
  root : ∀ u, r = some u → ∀ z : Fin 4 → ℝ,
    (∑ m, z (cutState (R.starBits L m u))) =
      (4 * L.scale) * ∑ j, if j = s then 0 else z j

/-- An offer table supplies a generic block law. -/
theorem block_rows {I : Type} [Fintype I] [DecidableEq I]
    (L : Layout I) (r : Option Hub) (s : Fin 4)
    (has : Offers L r (if r = none then 0 else s))
    (p : Hub → Fin 4 → ℝ) (hp : ∀ v, PriceBound (p v)) :
    ∃ R, BlockLaw L R r s p := by
  choose mark hmark using fun v => priced_split L (hp v)
  obtain ⟨a,he,hp',hf,hl,hc⟩ := has mark
  refine ⟨decode L a,he,?_,?_,hf,hl,?_,?_⟩
  · rintro rfl
    exact routes_across fun m c => ⟨_,hp' m c⟩
  · rintro u rfl
    exact routes_exterior fun m c => ⟨_,hp' m c⟩
  · intro v hv
    specialize hc v
    rw [checkAt,if_neg hv] at hc
    exact hmark v _ _ (fun m => he m v) ((hc _).2 (Or.inl rfl))
      (fun j => (hc j).1)
  · rintro u rfl z
    specialize hc u
    rw [checkAt,if_pos rfl] at hc
    exact omitted_sum hc z

#print axioms block_rows
end
end RailBridge.Branch.Generic
