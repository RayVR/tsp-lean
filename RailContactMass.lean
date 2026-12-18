import RailPatternMass

/-!
# A mean of two thirds at each of the four contacts

The total mass of the four-contact states is one third.
Each pair has the same mass as its complementary pair.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

theorem contacts_iff {I : Type} [Fintype I] {p : I → ℝ} {t : I → Fin 7} {q : Fin 7 → ℝ}
    (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (ht : ∑ i, p i = 1) :
    (∀ c : Bool × Bool → ℝ, (∑ i, p i * ∑ k, c (corner (t i) k)) =
      2/3 * ∑ z, c z) ↔
    q 0 = q 1 ∧ q 2 = q 3 ∧ q 4 = q 5 ∧ q 6 = 1/3 := by
  have hq : ∑ j, q j = 1 := by
    simpa [ht] using (pattern_sum hp (fun _ => 1)).symm
  norm_num [Fin.sum_univ_succ] at hq
  have total (c : Bool × Bool → ℝ) :
      (∑ i, p i * ∑ k, c (corner (t i) k)) =
        (q 0 + q 2 + q 4 + q 6) * c (false,false) +
        (q 0 + q 3 + q 5 + q 6) * c (false,true) +
        (q 1 + q 2 + q 5 + q 6) * c (true,false) +
        (q 1 + q 3 + q 4 + q 6) * c (true,true) := by
    rw [pattern_sum hp (fun j => ∑ k, c (corner j k))]
    let a := c (false,false)
    let b := c (false,true)
    let d := c (true,false)
    let e := c (true,true)
    have hrow (j : Fin 7) : (∑ k, c (corner j k)) =
        ![a+b,d+e,a+d,b+e,a+e,b+d,a+(b+(d+e))] j := by
      fin_cases j <;> simp +decide [Fin.sum_univ_succ, arity, corner, a, b, d, e]
    simp_rw [hrow]
    norm_num [Fin.sum_univ_succ, a, b, d, e]
    ring!
  simp_rw [total, Fintype.sum_prod_type, Fintype.sum_bool]
  constructor
  · intro h
    have h₀ := h (fun z => if z = (false,false) then 1 else 0)
    have h₁ := h (fun z => if z = (false,true) then 1 else 0)
    have h₂ := h (fun z => if z = (true,false) then 1 else 0)
    have h₃ := h (fun z => if z = (true,true) then 1 else 0)
    norm_num at h₀ h₁ h₂ h₃
    exact ⟨by linarith!, by linarith!, by linarith!, by linarith!⟩
  · rintro ⟨h₀,h₂,h₄,h₆⟩ c
    have he : q 1 + q 3 + q 5 + q 6 = 2/3 := by linarith!
    rw [h₀,h₂,h₄,he]
    ring

#print axioms contacts_iff

end
end RailBridge.Join.TwoRails
