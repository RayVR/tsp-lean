import Rungs.Admissible
import Rungs.Exact

/-!
# Four thirds with a saving on each original rung
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E H : Type} [Fintype E] [Fintype H]
    {g : E → V × V} {a : H → Pin → V} {n : E → ℕ}

open TSPRealTours FractionalCuts

theorem sets_price [DecidableEq E] {I : Type} [Fintype I] (S : I → Finset E)
    (q : ℕ) (n : E → ℕ) (hc : ∀ e, (∑ i, if e ∈ S i then 1 else 0) = q * n e) (w : E → ℝ) :
    (∑ i, ∑ e ∈ S i, w e) = q * target n w := by
  have hk (A : Finset E) : (∑ e ∈ A, w e) = ∑ e, if e ∈ A then w e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [hk]
  rw [sum_comm,target,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have h := congrArg (Nat.cast (R := ℝ)) (hc e)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at h
  simpa only [sum_mul,ite_mul,one_mul,zero_mul,mul_assoc] using congrArg (· * w e) h

variable [Fintype V] [DecidableEq V] [Nontrivial V]

def saving (g : E → V × V) (n : E → ℕ) (c : V → V → ℝ) :=
  ∑ e, (4 - n e : ℝ) * c (g e).1 (g e).2

omit [Nontrivial V] in
theorem charges (g : E → V × V) (a : H → Pin → V) (n : E → ℕ)
    (t : H → 𝔽) (c : V → V → ℝ) (cs : ∀ i j, c i j = c j i) :
    target (counts n) (fun e => c (close g a t e).1 (close g a t e).2) + saving g n c =
      8 * objective c (graphPoint 4 (close g a t)) := by
  rw [graphPoint_cost _ _ c cs]
  simp only [saving,counts,target,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Nat.cast_ofNat,close,sub_mul,sum_sub_distrib,← mul_sum]
  ring

/-- One tour list works for every symmetric metric. A quota of three
saves one sixth of the edge price. The four new edges have quota four. -/
theorem Piece.tours (h : Piece g n a) (t : H → 𝔽) (r : V) :
    ∃ q : ℕ, 0 < q ∧ ∃ L : Fin (6*q) → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (L i) r) / (6 * (q : ℝ)) + saving g n c / 6 ≤
        4/3 * objective c (graphPoint 4 (close g a t)) := by
  classical
  obtain ⟨q,hq,S,hS,hc⟩ := h.rule.sets t
  choose L hl hw using fun i => parity_completion_tour (F := ∅) r (hS i).1
    (by simpa using (hS i).2)
  refine ⟨q,hq,L,hl,fun c cs cz ct => ?_⟩
  let w e := c (close g a t e).1 (close g a t e).2
  have hb : (∑ i, pathCost c r (L i) r) ≤ ∑ i, ∑ e ∈ S i, w e :=
    sum_le_sum fun i _ => by simpa [w] using hw i c cs cz ct
  rw [sets_price S q (counts n) hc w] at hb
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have he : target (counts n) w + saving g n c =
      8 * objective c (graphPoint 4 (close g a t)) := charges g a n t c cs
  linarith only [hb,congrArg ((q:ℝ) * ·) he]

#print axioms Piece.tours

end
end RailBridge.Rungs
