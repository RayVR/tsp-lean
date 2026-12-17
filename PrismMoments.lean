import PrismResidual
import PrismSigned
import PrismUpper
import SubtourMoments

namespace PrismForest
open Finset ForestMoments LiftedSubtour FractionalCuts

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The moment depends only on the three endpoint counts.
A set that cannot be a forest has weight zero. -/
def moment (S : Finset (V I × V I)) : ℝ :=
  if Valid S then
    N (monoCount S false) (monoCount S true) (mixedCount S) /
      ((Fintype.card I - 1).factorial : ℝ)
  else 0

@[simp] theorem moment_empty : moment (∅ : Finset (V I × V I)) = 1 := by
  rw [moment,if_pos Valid.empty,monoCount_empty,monoCount_empty,mixedCount_empty,N_zero_zero]
  exact div_self (by exact_mod_cast (Nat.factorial_pos _).ne')

variable {S : Finset (V I × V I)} {u v : V I}

theorem moment_fixed (h : fixed S u v) : moment (insert (u,v) S) = moment S := by
  have he : Valid (insert (u,v) S) ↔ Valid S := by
    rw [valid_insert_iff]
    exact ⟨And.left,fun hS => ⟨hS,Or.inl h⟩⟩
  simp only [moment,he,monoCount_insert_fixed h,mixedCount_insert_fixed h]

theorem moment_vertical (S : Finset (V I × V I)) (u : V I) :
    moment (insert (u,(u.1,!u.2)) S) = moment S :=
  moment_fixed (Or.inl ⟨rfl,by cases u.2 <;> simp⟩)

theorem moment_oblique (S : Finset (V I × V I)) (u v : V I)
    (hi : u.1 ≠ v.1) (hb : u.2 ≠ v.2) : moment (insert (u,v) S) = 0 := by
  have hn : ¬ Valid (insert (u,v) S) := by
    intro h
    rcases h.allowed u v (Or.inl (mem_insert_self _ _)) with h | h
    · exact hi h.1
    · exact hb h.2
  exact if_neg hn

/-- A horizontal edge joins two paths.
The two mixed paths give a different ratio from the other joins. -/
private theorem moment_join (hS : Valid S) (hr : 3 ≤ mixedCount S)
    (hh : horizontal u v) (hu : free S u) (hv : free S v) (hn : ¬ linked S u v) :
    moment (insert (u,v) S) = moment S *
      (if mixedPart S (part S u) ∧ mixedPart S (part S v)
        then b (monoCount S u.2) (mixedCount S) else a (monoCount S u.2) (mixedCount S)) := by
  let T := insert (u,v) S
  have hT : Valid T := valid_insert_iff.mpr ⟨hS,Or.inr ⟨hh,hu,hv,hn⟩⟩
  rw [moment,if_pos hT,moment,if_pos hS,div_mul_eq_mul_div]
  apply congrArg (fun x : ℝ => x / ((Fintype.card I - 1).factorial : ℝ))
  by_cases hm : mixedPart S (part S u) ∧ mixedPart S (part S v)
  · rw [if_pos hm]
    obtain ⟨hp,hq,hmix⟩ := counts_insert_mixed hS hh hu hv hn hm.1 hm.2
    have he : mixedCount T = mixedCount S - 2 := by rw [hmix,Nat.add_sub_cancel]
    rw [he]
    cases hc : u.2 <;> simp only [hc,Bool.not_false,Bool.not_true] at hp hq
    · rw [hp,hq,N_succ_right_sub_two _ _ _ hr]
    · rw [hp,hq,N_succ_left_sub_two _ _ _ hr]
  · rw [if_neg hm]
    obtain ⟨hp,hq,hmix⟩ := counts_insert_not_mixed hS hh hu hv hn hm
    have hpos : 0 < monoCount S u.2 := by omega
    have he : monoCount T u.2 = monoCount S u.2 - 1 := by rw [hp,Nat.add_sub_cancel]
    rw [hmix]
    cases hc : u.2 <;> simp only [hc,Bool.not_false,Bool.not_true] at he hq hpos
    · rw [he,hq,N_pred_left _ _ _ hpos (by omega)]
    · rw [he,hq,N_pred_right _ _ _ hpos (by omega)]

/-- At a positive forest, the next moment is its mass times the conditional edge weight. -/
theorem moment_insert (hS : Valid S) (hr : 3 ≤ mixedCount S) (u v : V I) :
    moment (insert (u,v) S) = moment S * ((fixedWeight S u v : ℝ) + residual hS u v) := by
  rw [residual,hS.y_eq,fixedWeight]
  by_cases h : fixed S u v
  · have hbad : ¬ (horizontal u v ∧ free S u ∧ free S v ∧ ¬ linked S u v) :=
      fun h' => h'.2.2.2 (fixed_linked h)
    rw [if_pos h,if_neg hbad,moment_fixed h,Nat.cast_one,add_zero,mul_one]
  rw [if_neg h,Nat.cast_zero,zero_add]
  split
  · rename_i hh
    exact moment_join hS hr hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  · rename_i hbad
    have hn : ¬ Valid (insert (u,v) S) :=
      fun he => hbad ((valid_insert_iff.mp he).2.resolve_left h)
    rw [moment,if_neg hn,mul_zero]

variable {d : ℕ}

/-- Each condition can remove at most two mixed components.
Three mixed components suffice for all subtour inequalities. -/
theorem feasible_positive (hn : 2*d+3 ≤ Fintype.card I) (S : Finset (V I × V I))
    (hd : S.card ≤ d) :
    feasible (moment S) (fun u v => moment (insert (u,v) S)) := by
  by_cases hS : Valid S
  · have hr : 3 ≤ mixedCount S := by have := card_le_mixedCount_add hS; omega
    have hpos : 0 ≤ moment S := by
      rw [moment,if_pos hS]
      exact div_nonneg (N_pos _ _ _ (by omega)).le (Nat.cast_nonneg _)
    have he : 3 ≤ (FreeEndpoints.mixed (firstEnd hS) (lastEnd hS) Prod.snd).card := by
      rw [hS.mixed_card_eq]
      exact hr
    simp only [moment_insert hS hr]
    exact hS.feasible_add_scaled he hpos
  · have hzero (u v : V I) : moment (insert (u,v) S) = 0 :=
      if_neg (fun h => hS (h.mono (subset_insert _ _)))
    simp only [hzero,show moment S = 0 from if_neg hS]
    exact feasible_zero

/-- Signed tests keep the Held–Karp optimum through level `d`. -/
theorem signed_optimum (hn : 2*d+3 ≤ Fintype.card I) :
    Signed d (moment (I := I)) ∧
      objective CombGap.cost (fun u v : V I => moment {(u,v)}) = 4 * (Fintype.card I : ℝ) := by
  have hp := feasible_positive hn
  refine ⟨⟨moment_empty,PrismSigned.feasible_eval moment d hp
    (fun S _ => moment_vertical S) (fun S _ => moment_oblique S)⟩,?_⟩
  exact PrismSigned.objective_eq moment d hp (fun S _ => moment_vertical S)
    (fun S _ => moment_oblique S) moment_empty

/-- On an odd prism, level `(p-1)/2` is the first level that excludes the LP value.
Here `p` is the number of columns. -/
theorem signed_threshold [Nontrivial I] (hodd : Odd (Fintype.card I)) (d : ℕ) :
    (∃ m : Finset (V I × V I) → ℝ, Signed d m ∧
      objective CombGap.cost (fun u v => m {(u,v)}) ≤ 4 * (Fintype.card I : ℝ)) ↔
      2*d + 3 ≤ Fintype.card I := by
  constructor
  · rintro ⟨m,h,hl⟩
    obtain ⟨k,hk⟩ := hodd
    by_contra hn
    have hs : Signed k m := h.mono (by omega)
    have he := PrismUpper.conditioned_strict k hk m hs.normalized
      (fun S hS u v => ⟨(hs.positive S hS).nonneg_x u v,(hs.positive S hS).le_q u v⟩)
      (fun S hS => (hs.positive S hS).symm) (fun S hS => (hs.positive S hS).diag)
      (fun S hS => (hs.positive S hS).row_sum) hs.projection
    exact (not_le_of_gt he) hl
  · intro hn
    exact ⟨moment,(signed_optimum hn).1,(signed_optimum hn).2.le⟩

/-- All column cuts have weight two at the moment solution. -/
theorem moment_column_cuts [Nontrivial I] (hn : 2*d+3 ≤ Fintype.card I) (i : I) :
    cutWeight (fun u v : V I => moment {(u,v)}) (CombGap.column i) = 2 := by
  obtain ⟨hs,hc⟩ := signed_optimum hn
  exact CombGap.lp_columns ⟨hs.projection,fun _ hy => hc.trans_le (CombGap.lp_lower hy)⟩ i

#print axioms signed_threshold
#print axioms moment_column_cuts
#print axioms moment_insert
#print axioms feasible_positive
#print axioms signed_optimum
end
end PrismForest
