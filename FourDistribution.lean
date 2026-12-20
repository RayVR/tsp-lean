import FourPort

/-!
# One mixture for a four-port shore

A `FourPort` shore has a price condition for each edge weight.
This condition gives one mixture of response triples with each edge load less than or equal to its limit.
-/

namespace RailBridge.TwoPort

open Finset

variable {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Port → V} {B : Finset E}

/-- A `FourPort` shore gives one mixture of response triples with each edge load less than or equal to its limit. -/
theorem FourPort.distribution (hg : FourPort g a B) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (S H : I → Fin 3 → Finset E),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∀ j i, Response g (ends a i) false (S j i) (H j i)) ∧
      ∀ e, (∑ j, p j * ∑ i, if e ∈ H j i then (1:ℝ) else 0) ≤
        if e ∈ B then (1:ℝ) / 2 else 0 := by
  classical
  let I := {x : (Fin 3 → Finset E) × (Fin 3 → Finset E) //
    ∀ i, Response g (ends a i) false (x.1 i) (x.2 i)}
  let L : I → E → ℝ := fun j e => ∑ i, if e ∈ j.val.2 i then (1 : ℝ) else 0
  let b : E → ℝ := fun e => if e ∈ B then (1 : ℝ) / 2 else 0
  have hload (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
      ∃ j : I, ∑ e, L j e * w e ≤ ∑ e, b e * w e := by
    obtain ⟨S, H, hR, hprice⟩ := hg.price w hw
    refine ⟨⟨(S, H), hR⟩, ?_⟩
    have hLsum : (∑ e, L ⟨(S, H), hR⟩ e * w e) = ∑ i, ∑ e ∈ H i, w e := by
      simp only [L, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
    have hbsum : (∑ e, b e * w e) = (1 / 2) * ∑ e ∈ B, w e := by
      simp only [b, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
    rw [hLsum, hbsum]
    linarith
  obtain ⟨p, hp, hp1, hL⟩ := load_distribution (b := b) L hload
  exact ⟨I, inferInstance, p, fun j => j.val.1, fun j => j.val.2, hp, hp1, fun j => j.property, hL⟩

#print axioms FourPort.distribution

end RailBridge.TwoPort
