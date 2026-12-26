import OddRotations
import ConnectedLayers
import HalfRounding

/-!
# A metric with two positive distances

The arcs of two permutations have price one. Other edges have price two.
A feasible half sum has optimal cost. The sign condition forces each
tour to use an edge of price two.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts TSPRealTours Transport
variable {V I J : Type} [DecidableEq V] {P Q R : Perm V}

/-- The unit edges permit both orientations of either permutation. -/
def charge (P Q : Perm V) (v w : V) : ℝ :=
  if v = w then 0 else if w = P v ∨ w = Q v ∨ v = P w ∨ v = Q w then 1 else 2

theorem charge_symm (P Q : Perm V) (v w : V) : charge P Q v w = charge P Q w v := by
  by_cases h : v = w
  · rw [h]
  simp only [charge,if_neg h,if_neg (Ne.symm h)]
  congr 1
  exact propext (by tauto)

@[simp] theorem charge_self (P Q : Perm V) (v : V) : charge P Q v v = 0 := by
  simp [charge]

theorem charge_pair (P Q : Perm V) {v w : V} (h : v ≠ w) :
    charge P Q v w = 1 ∨ charge P Q v w = 2 := by
  rw [charge,if_neg h]
  split <;> simp

theorem charge_nonneg (P Q : Perm V) (v w : V) : 0 ≤ charge P Q v w := by
  unfold charge
  split_ifs <;> norm_num

theorem charge_triangle (P Q : Perm V) (x y z : V) :
    charge P Q x z ≤ charge P Q x y + charge P Q y z := by
  by_cases h : x = y
  · simp [h]
  by_cases h' : y = z
  · simp [h']
  have hu : charge P Q x z ≤ 2 := by unfold charge; split_ifs <;> norm_num
  rcases charge_pair P Q h with h|h <;> rcases charge_pair P Q h' with h'|h' <;> linarith

variable [Fintype V]

private theorem cheap (P Q R : Perm V) (h : Choice P Q R) (hr : ∀ v, R v ≠ v) :
    (∑ v, charge P Q v (R v)) = Fintype.card V := by
  have he (v : V) : charge P Q v (R v) = 1 := by
    rw [charge,if_neg (hr v).symm,if_pos]
    exact (h v).imp_right Or.inl
  simp [he]

theorem charge_cost (hp : ∀ v, P v ≠ v) (hq : ∀ v, Q v ≠ v) :
    objective (charge P Q) (point P Q) = Fintype.card V := by
  have h := point_cost P Q (charge_symm P Q)
  rw [cheap P Q P (fun _ => .inl rfl) hp,cheap P Q Q (fun _ => .inr rfl) hq] at h
  linarith

theorem charge_optimal (hp : ∀ v, P v ≠ v) (hq : ∀ v, Q v ≠ v)
    (hx : SubtourFeasible (point P Q)) : IsLPOptimum (charge P Q) (point P Q) := by
  refine ⟨hx,fun y hy => ?_⟩
  rw [charge_cost hp hq]
  have he := HalfCuts.objective_const hy 1
  rw [Nat.cast_one,one_mul] at he
  rw [← he]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    (by norm_num)
  by_cases hij : i = j
  · subst j
    simp [hy.diag_zero]
  apply mul_le_mul_of_nonneg_right _ (hy.nonneg i j)
  rcases charge_pair P Q hij with h|h <;> rw [h]
  norm_num

theorem charge_bound (h : Choice P Q R) (hr : ∀ v, R v ≠ v)
    {d : V → I → 𝔽} (hb : BalancedOn R d) {L : AddGroupSeminorm (J → 𝔽)}
    {X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)} (hs : Short (charge P Q) L X) :
    L (∑ v, (X v).linear (d v)) ≤ Fintype.card V :=
  (hb.bound hs).trans_eq (cheap P Q R h hr)

theorem tour_lower {n m : ℕ} (hn : Odd n) (hm : Odd m)
    (hp : P^n = 1) (hq : (P⁻¹*Q)^m = 1)
    (hc : 4 ≤ Fintype.card (V × Fin 3)) (he : Even (Fintype.card (V × Fin 3)))
    {r : V × Fin 3} {l : List (V × Fin 3)} (hl : IsTour r l) :
    (Fintype.card (V × Fin 3) : ℝ) + 1 ≤ pathCost (charge (tri P) (tri Q)) r l r := by
  obtain ⟨T,ht,hg⟩ := tour_cycle_arcs hl
  haveI : Nontrivial (V × Fin 3) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hh := no_cycle hn hm hp hq hc he ht
  obtain ⟨u,hu⟩ := not_forall.mp hh
  let c := charge (tri P) (tri Q)
  have hu' : c u (T u) = 2 := by
    unfold c
    rw [charge,if_neg (ht.apply_ne Set.nontrivial_univ
      (Set.mem_univ u)).symm,if_neg hu]
  rw [← TourDecomposition.sum_arcs_eq_pathCost _ _ _ hl,hg,
    sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  have ha (v) : (1 : ℝ) + (if v = u then 1 else 0) ≤ c v (T v) := by
    by_cases hv : v = u
    · rw [hv,hu']
      norm_num
    rw [if_neg hv,add_zero]
    rcases charge_pair (tri P) (tri Q)
      (ht.apply_ne Set.nontrivial_univ (Set.mem_univ v)).symm with h|h <;>
      unfold c <;> rw [h]
    norm_num
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    nsmul_eq_mul,mul_one] using sum_le_sum (fun v (_ : v ∈ univ) => ha v)

#print axioms charge_optimal
#print axioms charge_bound
#print axioms tour_lower

end
end RailBridge.Lanes
