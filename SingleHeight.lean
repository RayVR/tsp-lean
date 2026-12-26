import RepairHeights

/-!
# What a single test can detect

If the heights can change at every level, all the separate tests on
the full obstruction set reduce to the ordinary fractional cover inequalities.
-/

namespace RailBridge.Height
open Finset
noncomputable section

open Classical

variable {Ω E I : Type} [Fintype E] [Fintype I] {C : E → Set Ω}
    {S : I → Set Ω} {p : I → ℝ} {b : E → ℝ}

/-- A test on one family sees only the edges that can remove a state from it. -/
theorem single_iff {D : Set (Set Ω)} (hd : IsUpperSet D) (hz : (∅ : Set Ω) ∉ D)
    (hb : ∀ e, 0 ≤ b e) :
    Certificate C S p b {D} ↔
      mass p S D ≤ ∑ e, if ∃ U ∈ D, U \ C e ∉ D then b e else 0 := by
  constructor
  · rintro ⟨H,hm,hh,h⟩
    apply (h D (Set.mem_singleton _) hd hz).trans
    refine sum_le_sum fun e _ => ?_
    split
    · exact (sub_le_self _ (hh _ _).1).trans (hh _ _).2
    next hn =>
      exact sub_nonpos.mpr (hm e (fun U hu => by_contra fun h => hn ⟨U,hu,h⟩))
  intro h
  let P (e : E) (U : Set Ω) := U ∈ D ∧ U \ C e ∉ D
  have hp (e) : ∃ U, (∃ T, P e T) → P e U := by
    by_cases he : ∃ T, P e T
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    exact ⟨∅,fun h => (he h).elim⟩
  choose U hU using hp
  let H (e) (A : Set (Set Ω)) := if U e ∈ A then b e else 0
  have hm (e) : Monotone (H e) := by
    intro A B hs
    by_cases ha : U e ∈ A
    · simp [H,ha,hs ha]
    · simp only [H,if_neg ha]
      exact ite_nonneg (hb e) le_rfl
  refine ⟨H,hm,fun e A => ?_,?_⟩
  · unfold H
    split <;> simp [hb e]
  intro A ha _ _
  obtain rfl := Set.mem_singleton_iff.mp ha
  apply h.trans
  refine sum_le_sum fun e _ => ?_
  split
  next he =>
    have hu := hU e he
    simp [H,back,hu.1,hu.2]
  next => exact sub_nonneg.mpr (hm e (fun _ h => hd Set.diff_subset h))

/-- Single tests at the full state give exactly the fractional cover relaxation. -/
theorem separate_iff [Finite Ω] (hb : ∀ e, 0 ≤ b e) :
    (∀ D, Certificate C (fun _ : Unit => Set.univ) (fun _ => 1) b {D}) ↔
    ∀ x, 1 ≤ ∑ e, if x ∈ C e then b e else 0 := by
  constructor
  · intro h x
    let D : Set (Set Ω) := {U | x ∈ U}
    have he : IsUpperSet D := fun _ _ hs hu => hs hu
    have ht := (single_iff he (by simp [D]) hb).mp (h D)
    have hd (e) : (∃ U ∈ D, U \ C e ∉ D) ↔ x ∈ C e := by
      refine ⟨?_,fun hx => ⟨Set.univ,Set.mem_univ x,fun h => h.2 hx⟩⟩
      rintro ⟨U,hu,hn⟩
      exact by_contra fun hx => hn ⟨hu,hx⟩
    simp only [hd] at ht
    simpa [mass,D] using ht
  intro h D
  by_cases hd : IsUpperSet D ∧ (∅ : Set Ω) ∉ D
  · apply (single_iff hd.1 hd.2 hb).mpr
    by_cases hu : Set.univ ∈ D
    · obtain ⟨U,_,hm⟩ := D.toFinite.exists_minimal_le hu
      obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr
        (show U ≠ ∅ from fun h => hd.2 (h ▸ hm.1))
      simp only [mass,hu,if_true,Fintype.sum_unique]
      apply (h x).trans
      refine sum_le_sum fun e _ => ?_
      by_cases he : x ∈ C e
      · have ha : ∃ T ∈ D, T \ C e ∉ D :=
          ⟨U,hm.1,fun hm' => (hm.2 hm' Set.diff_subset hx).2 he⟩
        rw [if_pos he,if_pos ha]
      · rw [if_neg he]
        exact ite_nonneg (hb e) le_rfl
    simp only [mass,if_neg hu,sum_const_zero]
    exact sum_nonneg fun e _ => ite_nonneg (hb e) le_rfl
  refine ⟨fun _ _ => 0,fun _ _ _ _ => le_rfl,fun e _ => ⟨le_rfl,hb e⟩,?_⟩
  rintro A ha hup hz
  obtain rfl := Set.mem_singleton_iff.mp ha
  exact (hd ⟨hup,hz⟩).elim

#print axioms separate_iff

end
end RailBridge.Height
