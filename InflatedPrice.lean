import InflatedConnected
import InflatedParity

/-!
# Price bound on inflated paths

A price bound on port edges and path fees gives a price bound on all inflated edges.
The repair uses one minimum-cost copy of each segment on each inactive path.
-/

namespace RailBridge

open Finset RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] {r : V} {L : I → List V}
  {R : Equiv.Perm (I × Bool)} {D : Finset I} {S H : Finset (I × Bool)}

/-- Lift a price bound on the ports and inactive paths to all inflated edges. -/
theorem inflated_price
    (r : V) (hL : ∀ i, 2 ≤ (L i).length) (hc : ∀ v, ∃ i, v ∈ L i)
    (P : Finset (I × Bool))
    (hcore : ∀ w : I × Bool → ℝ, (∀ e, 0 ≤ w e) → ∀ u : I → ℝ, (∀ i, 0 ≤ u i) →
      ∃ (B : Finset I) (S H : Finset (I × Bool)),
      (∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ B then 0 else 1) ∧
      Connected (fun p : I × Bool => (p.1, (R p).1)) (S ∪ H) ∧
      Connected (fun p : I × Bool => (p.1, (R p).1)) (Sᶜ ∪ H) ∧
      (∑ e ∈ H, w e) + (∑ i ∈ B, u i) ≤ (∑ e ∈ P, w e) / 6 + (∑ i, u i) / 3)
    (w : (I × Bool) ⊕ (RailEdge L × Bool) → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ s h, EvenState (inflated r L R) s ∧ Connected (inflated r L R) (s ∪ h) ∧
      Connected (inflated r L R) (sᶜ ∪ h) ∧
      (∑ e ∈ h, w e) ≤
        ∑ e, Sum.elim (fun p => if p ∈ P then (1 : ℝ) / 6 else 0) (fun _ => 1 / 6) e * w e := by
  let c : RailEdge L → Bool := fun e =>
    if w (.inr (e, false)) ≤ w (.inr (e, true)) then false else true
  let u : I → ℝ := fun i =>
    ∑ k : Fin ((L i).length - 1), w (.inr (⟨i, k⟩, c ⟨i, k⟩))
  obtain ⟨B, S, H, hpar, hA, hB, hbound⟩ :=
    hcore (fun e => w (.inl e)) (fun e => hw (.inl e)) u
      (fun i => sum_nonneg fun k _ => hw _)
  obtain ⟨hjoin1, hjoin2⟩ := inflated_join r hL hc c hA hB
  refine ⟨pathColor L B S, pathRepair L B H c,
    inflated_even r hL hpar, hjoin1, hjoin2, ?_⟩
  have hrep : (∑ e ∈ pathRepair L B H c, w e) =
      (∑ e ∈ H, w (.inl e)) + ∑ i ∈ B, u i := by
    rw [pathRepair, sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    · trans ∑ x : I × Bool, if x ∈ H then w (.inl x) else 0
      · exact sum_congr rfl fun x _ => by by_cases hx : x ∈ H <;> simp [hx]
      · simp only [sum_ite_mem, univ_inter]
    · rw [Fintype.sum_prod_type]
      trans ∑ e : RailEdge L, if e.1 ∈ B then w (.inr (e, c e)) else 0
      · refine sum_congr rfl fun e _ => ?_
        cases hce : c e <;> by_cases he : e.1 ∈ B <;> simp [Fintype.sum_bool, hce, he]
      · rw [Fintype.sum_sigma]
        trans ∑ i : I, if i ∈ B then u i else 0
        · refine sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ B <;> simp [hi, u]
        · simp only [sum_ite_mem, univ_inter]
  have hrail : 2 * (∑ i : I, u i) ≤ ∑ e : RailEdge L × Bool, w (.inr e) := by
    calc
      2 * (∑ i : I, u i)
          = ∑ e : RailEdge L, 2 * w (.inr (e, c e)) := by
            rw [mul_sum]
            simpa only [u, mul_sum] using
              (Fintype.sum_sigma (fun e : RailEdge L => 2 * w (.inr (e, c e)))).symm
      _ ≤ ∑ e : RailEdge L, (w (.inr (e, true)) + w (.inr (e, false))) := by
            refine sum_le_sum fun e _ => ?_
            dsimp only [c]
            split_ifs <;> linarith
      _ = ∑ e : RailEdge L × Bool, w (.inr e) := by
            rw [Fintype.sum_prod_type]
            simp only [Fintype.sum_bool]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum]
  linarith

#print axioms inflated_price

end
end RailBridge
