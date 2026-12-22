import CubicFrame

/-!
# Cable stars

The three ports at a cubic vertex give its three incident cables.
Each port gives a different edge.
-/

namespace RailBridge.Branch

open Finset
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {d : B × Fin 3 ≃ E × Bool}

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
/-- A cable has two different endpoints. -/
theorem cable_ne (hd : Distinct d) (e : E) : (cable d e).1 ≠ (cable d e).2 := by
  rcases hfalse : d.symm (e, false) with ⟨b, j⟩
  rcases htrue : d.symm (e, true) with ⟨c, k⟩
  intro he
  change (d.symm (e, false)).1 = (d.symm (e, true)).1 at he
  rw [hfalse, htrue] at he
  have hbc : b = c := by simpa using he
  subst c
  have hjk : j = k := hd b (by
    have h₀ := d.apply_symm_apply (e, false)
    have h₁ := d.apply_symm_apply (e, true)
    rw [hfalse] at h₀
    rw [htrue] at h₁
    exact (congrArg Prod.fst h₀).trans (congrArg Prod.fst h₁).symm)
  have hpair := congrArg d (show (b, j) = (b, k) by simp [hjk])
  rw [← hfalse, d.apply_symm_apply, ← htrue, d.apply_symm_apply] at hpair
  exact Bool.false_ne_true (congrArg Prod.snd hpair)

omit [Fintype B] in
/-- Each port gives one of the cables incident with the vertex. -/
theorem cable_star (hd : Distinct d) (b : B) :
    Paired.star (cable d) b = univ.image (fun j => (d (b, j)).1) := by
  ext e
  simp only [Paired.star, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro he
    have hend : (cable d e).1 = b ∨ (cable d e).2 = b := by
      by_cases h₀ : (cable d e).1 = b <;> by_cases h₁ : (cable d e).2 = b <;>
        simp_all
    rcases hend with h | h
    · refine ⟨(d.symm (e, false)).2, ?_⟩
      have hinv : (b, (d.symm (e, false)).2) = d.symm (e, false) :=
        Prod.ext h.symm rfl
      rw [hinv, d.apply_symm_apply]
    · refine ⟨(d.symm (e, true)).2, ?_⟩
      have hinv : (b, (d.symm (e, true)).2) = d.symm (e, true) :=
        Prod.ext h.symm rfl
      rw [hinv, d.apply_symm_apply]
  · rintro ⟨j, hj⟩
    subst e
    rcases hbit : (d (b, j)).2 with _ | _
    · have hpair : d (b, j) = ((d (b, j)).1, false) := Prod.ext rfl hbit
      have hend : (cable d (d (b, j)).1).1 = b := by
        change (d.symm ((d (b, j)).1, false)).1 = b
        rw [← hpair, d.symm_apply_apply]
      have hother : (cable d (d (b, j)).1).2 ≠ b := fun h =>
        cable_ne hd _ (hend.trans h.symm)
      simp [hend, hother]
    · have hpair : d (b, j) = ((d (b, j)).1, true) := Prod.ext rfl hbit
      have hend : (cable d (d (b, j)).1).2 = b := by
        change (d.symm ((d (b, j)).1, true)).1 = b
        rw [← hpair, d.symm_apply_apply]
      have hother : (cable d (d (b, j)).1).1 ≠ b := fun h =>
        cable_ne hd _ (h.trans hend.symm)
      simp [hend, hother]

omit [Fintype B] in
theorem cable_degree (hd : Distinct d) (T : Finset E) (b : B) :
    (T ∩ Paired.star (cable d) b).card =
      ∑ j : Fin 3, if (d (b,j)).1 ∈ T then 1 else 0 := by
  rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter,
    cable_star hd, sum_image (hd b).injOn]

#print axioms cable_ne
#print axioms cable_star
#print axioms cable_degree

end
end RailBridge.Branch
