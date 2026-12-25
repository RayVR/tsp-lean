import PairConnectionPrice

/-!
# The price inequality from three rows

Each pair needs one repair in the three rows. Charge the smaller edge price.
The fixed set F needs a separate allowance in each row.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Equiv.Perm (I × Bool)} {u v : J → I × Bool} {site : I → B}
open Chords
variable {U : I → I × Bool → 𝔽} {F : Finset (I × Bool)} {w : I × Bool → ℝ}

/-- The pairs can overlap. The budget must include each pair in the list. -/
theorem PairRows.price (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p)
    (h : Connects R u v F) {x : Fin 3 → I × Bool → 𝔽} (hx : PairRows R u v x)
    (hb : 6 * (∑ p ∈ F, w p) + 2 * (∑ j, min (w (u j)) (w (v j))) ≤ ∑ p, w p) :
    ∃ D : Fin 3 → Finset I, (∀ i, (univ.filter fun k => i ∈ D k).card = 2) ∧
      (∑ k, cheaper R U w (D k)) ≤ 2 * ∑ p, w p := by
  refine ⟨fun k => changes R (x k),fun i => ?_,?_⟩
  · simpa only [changes,mem_filter,mem_univ,true_and] using hx.2.1 i
  let m (j) := min (w (u j)) (w (v j))
  have he (j) : (∑ k, if x k (u j) + x k (v j) = 0 then m j else 0) = m j := by
    have ht := filter_card_add_filter_neg_card_eq_card (s := univ)
      (fun k => x k (u j) + x k (v j) = 1)
    have hn : ∀ a : 𝔽, (¬ a = 1) ↔ a = 0 := by decide
    simp only [hx.2.2 j,hn,card_univ,Fintype.card_fin] at ht
    have hc : (univ.filter fun k => x k (u j) + x k (v j) = 0).card = 1 := by omega
    rw [← sum_filter,sum_const,hc,one_smul]
  apply (sum_le_sum fun k _ => cheaper_pair_bound hr hU hw h (hx.1 k)).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm (s := univ)
    (t := univ) (f := fun k j => if x k (u j) + x k (v j) = 0 then m j else 0)]
  simp only [he]
  unfold m
  push_cast
  linarith

#print axioms PairRows.price

end
end RailBridge.Pairs
