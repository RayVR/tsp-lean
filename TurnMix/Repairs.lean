import TurnMix.List
import MarkedSplitCover

/-!
# Integral repairs for the prescribed turns

Multiply the sample counts before the choice of repairs.
The integral packing theorem needs no extra repetition.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

variable {J : Type} [Fintype J] {m : ℕ} {S : J → Finset E}

omit [Fintype V] in
theorem membership_parity (he : EvenState g X) : Parity g (fun e => decide (e ∈ X)) := by
  intro v
  have h := even_inter_border he {v}
  rw [inter_comm,show border g {v} = star g v by ext; simp [mem_border,Paired.star],
    ← filter_mem_eq_inter,card_filter] at h
  refine (show (∑ e ∈ star g v, (decide (e ∈ X)).toNat) =
    ∑ e ∈ star g v, if e ∈ X then 1 else 0 from ?_).symm ▸ h
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ X <;> simp [he]

theorem turn_repairs [Nonempty V] (hg : Quartic g)
    (hp : ∀ D, (∑ j, pairExcess g D (S j)) ≤ 199 * (m : ℝ) * (univ \ D).card) :
    ∃ F : J × Bool → Finset E,
      (∀ i, Connected g (color (fun e => decide (e ∈ S i.1)) i.2 ∪ F i)) ∧
      ∀ e, copies F e ≤ 199*m := by
  let T (i : J × Bool) := color (fun e => decide (e ∈ S i.1)) i.2
  have hc := connected_of_four_cuts hg.cuts
  refine repair_pack (g := fun _ : J × Bool => g) (S := T) (b := fun _ => 199*m) (fun _ => hc) ?_
  intro P
  have h (j) : pairExcess g Pᶜ (S j) = ((∑ b, repairRank g (T (j,b)) P : ℕ) : ℝ) := by
    have h₁ : T (j,true) = S j := by ext; simp [T,color]
    have h₂ : T (j,false) = univ \ S j := by ext; simp [T,color]
    rw [Fintype.sum_bool,h₁,h₂,pairExcess,parts_repair hc,parts_repair hc]
    push_cast
    ring
  have hh := hp Pᶜ
  simp only [h,show univ \ Pᶜ = P by ext; simp] at hh
  rw [Fintype.sum_prod_type,sum_const,smul_eq_mul,mul_comm]
  exact_mod_cast hh

#print axioms turn_repairs

end
end RailBridge.FactorSwap
