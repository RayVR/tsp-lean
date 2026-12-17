import TwistTable

/-!
# Compressed cuts for the twisted prism

Each admissible cut is a union of complete node blocks. A finite check on the
ten node blocks gives the cut bound.
-/

namespace TwistedPrism

open Finset FractionalCuts

noncomputable section

set_option maxHeartbeats 1000000 in
/-- A cut of complete blocks has weight 8/3 or more for these sizes. -/
theorem blocks (S : Finset (Fin 18)) (hS : 2 ≤ S.card) (hp : 2 ≤ Sᶜ.card)
    (h : ∀ u v, node u = node v → u ∈ S → v ∈ S) :
    8 / 3 ≤ cutWeight point S := by
  classical
  let B : Finset (Fin 10) := S.image node
  have hmem (u : Fin 18) : u ∈ S ↔ node u ∈ B := by
    constructor
    · intro hu
      exact mem_image.mpr ⟨u, hu, rfl⟩
    · intro hu
      obtain ⟨v, hv, hvu⟩ := mem_image.mp hu
      exact h v u hvu hv
  have hset : univ.filter (fun u : Fin 18 => node u ∈ B) = S := by
    ext u
    simp [hmem]
  have hcompl : univ.filter (fun u : Fin 18 => node u ∉ B) = Sᶜ := by
    ext u
    simp [hmem]
  have hfinite : ∀ B : Finset (Fin 10),
      2 ≤ (univ.filter fun u : Fin 18 => node u ∈ B).card →
      2 ≤ (univ.filter fun u : Fin 18 => node u ∉ B).card →
      96 ≤ ∑ u : Fin 18, ∑ v : Fin 18,
        if node u ∈ B ∧ node v ∉ B then units (node u) (node v) else 0 := by
    decide +kernel
  have hunits : 96 ≤ ∑ u : Fin 18, ∑ v : Fin 18,
      if node u ∈ B ∧ node v ∉ B then units (node u) (node v) else 0 := by
    apply hfinite B
    · simpa [hset] using hS
    · simpa [hcompl] using hp
  have hcast : (96 : ℝ) ≤ ∑ u : Fin 18, ∑ v : Fin 18,
      if node u ∈ B ∧ node v ∉ B then (units (node u) (node v) : ℝ) else 0 := by
    exact_mod_cast hunits
  unfold cutWeight crossWeight point
  rw [← hset]
  have hc : (univ.filter (fun u : Fin 18 => node u ∈ B))ᶜ =
      univ.filter (fun u : Fin 18 => node u ∉ B) := by
    ext u
    simp
  rw [hc]
  calc
    (8 : ℝ) / 3 = 96 / 36 := by norm_num
    _ ≤ (∑ u : Fin 18, ∑ v : Fin 18,
        if node u ∈ B ∧ node v ∉ B then (units (node u) (node v) : ℝ) else 0) / 36 := by
      exact div_le_div_of_nonneg_right hcast (by norm_num)
    _ = ∑ u ∈ univ.filter (fun u : Fin 18 => node u ∈ B),
        ∑ v ∈ univ.filter (fun v : Fin 18 => node v ∉ B),
          (units (node u) (node v) : ℝ) / 36 := by
      rw [Finset.sum_div]
      simp only [sum_filter, mem_univ, true_and]
      apply sum_congr rfl
      intro u hu
      by_cases huB : node u ∈ B
      · simp only [huB, true_and, if_true]
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro v hv
        by_cases hvB : node v ∈ B <;> simp [hvB]
      · simp [huB]

#print axioms blocks

end

end TwistedPrism
