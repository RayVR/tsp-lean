import PathSystems

/-!
A standard sum-of-squares witness with a fixed edge gives a path witness after edge removal.
-/

namespace PathSystems
open Finset Localizing StandardSA StandardSOS

variable {V : Type} [Fintype V] [LinearOrder V]

private theorem psd_mask {E : Type*} [DecidableEq E] {d : ℕ} (e : E)
    {M M' : Finset E → ℝ} (hM : PSD d M)
    (hEq : ∀ U, U.card ≤ 2 * d → M' U = if e ∈ U then 0 else M U) :
    PSD d M' := by
  intro T _ S c hS
  let c' : T → ℝ := fun i => if e ∈ S i then 0 else c i
  have hsum :
      (∑ i : T, ∑ j : T, c' i * c' j * M (S i ∪ S j)) =
        ∑ i : T, ∑ j : T, c i * c j * M' (S i ∪ S j) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hcard : (S i ∪ S j).card ≤ 2 * d := by
      have hu := card_union_le (S i) (S j)
      have hi := hS i
      have hj := hS j
      omega
    rw [hEq (S i ∪ S j) hcard]
    by_cases hi : e ∈ S i <;> by_cases hj : e ∈ S j <;> simp [c', hi, hj]
  rw [← hsum]
  exact hM T S c' hS

omit [Fintype V] in
private theorem linearResidual_drop (e : Edge V) (y : Finset (Edge V) → ℝ)
    (s U : Finset (Edge V)) (hfix : y (insert e U) = y U) :
    linearResidual (drop e y) (-rhs e s) s (fun _ => 1) U =
      if e ∈ U then 0 else linearResidual y (-2) s (fun _ => 1) U := by
  by_cases hU : e ∈ U
  · rw [if_pos hU]
    unfold linearResidual drop
    rw [if_pos hU, mul_zero, zero_add]
    refine sum_eq_zero fun a _ => ?_
    rw [if_pos (mem_insert_of_mem hU), mul_zero]
  · rw [if_neg hU]
    unfold linearResidual
    simp only [one_mul]
    have hdropU : drop e y U = y U := if_neg hU
    rw [hdropU]
    by_cases hs : e ∈ s
    · rw [rhs, if_pos hs]
      rw [← add_sum_erase s (fun a => drop e y (insert a U)) hs,
        ← add_sum_erase s (fun a => y (insert a U)) hs]
      have hdropE : drop e y (insert e U) = 0 := if_pos (mem_insert_self e U)
      have hsum : ∑ a ∈ s.erase e, drop e y (insert a U) =
          ∑ a ∈ s.erase e, y (insert a U) := by
        refine sum_congr rfl fun a ha => ?_
        have hne : e ≠ a := (mem_erase.mp ha).1.symm
        exact if_neg (by simp [hne, hU])
      rw [hdropE, hsum, hfix]
      ring
    · rw [rhs, if_neg hs]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      have hne : e ≠ a := fun h => hs (h ▸ ha)
      exact if_neg (by simp [hne, hU])

/-- Removal of a fixed edge gives a witness for the path relaxation. -/
theorem sos_drop {r : ℕ} (hr : 1 ≤ r) (e : StandardSA.Edge V)
    {y : Finset (StandardSA.Edge V) → ℝ}
    (hy : StandardSOS.Feasible r y)
    (hfix : ∀ S, S.card ≤ 2 * r - 1 → y (insert e S) = y S) :
    SOS e r (drop e y) := by
  have hpsd : PSD r (drop e y) :=
    psd_mask e hy.psd fun _ _ => rfl
  have hpsdSucc : PSD ((r - 1) + 1) (drop e y) := by
    rwa [Nat.sub_add_cancel hr]
  refine {
    normalized := by
      simp [drop, hy.normalized]
    truncated := fun S hS => by
      by_cases he : e ∈ S
      · exact if_pos he
      · rw [drop, if_neg he]
        exact hy.truncated S hS
    psd := hpsd
    lower_box_psd := fun a => psd_insert hpsdSucc a
    upper_box_psd := fun a => psd_sub_insert hpsdSucc a
    subtour_psd := fun f hf => by
      refine psd_mask e (hy.subtour_psd f hf) fun U hU => ?_
      have hUr : U.card ≤ 2 * r - 1 := by omega
      exact linearResidual_drop e y (cutEdges f) U (hfix U hUr)
    degree := fun S hS i => by
      have hres := linearResidual_drop e y (incidentEdges i) S (hfix S hS)
      have hdeg := hy.degree S hS i
      unfold linearResidual at hres
      simp only [one_mul] at hres
      by_cases hmem : e ∈ S
      · rw [if_pos hmem] at hres
        linarith
      · rw [if_neg hmem] at hres
        linarith }

#print axioms sos_drop

end PathSystems
