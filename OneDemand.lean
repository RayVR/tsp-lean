import LaminarBits

/-!
# A single bit cannot retain the optimum at odd order

At unit costs the full LP minimum is the number of cities.
A single balanced bit permits pairs of active cities. Even arbitrary
group lengths cannot charge for more than the number of such cities.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts
variable {V J : Type} [Fintype V] {d : V → Unit → 𝔽}
    {L : AddGroupSeminorm (J → 𝔽)} {X : V → (Unit → 𝔽) →ᵃ[𝔽] (J → 𝔽)}

omit [Fintype V] in
private theorem active_pair (h : ∀ i j t, L (X i t + X j t) ≤ 1) (u v : V) :
    L ((X u).linear 1 + (X v).linear 1) ≤ 2 := by
  rw [← difference (X u) 1 0,← difference (X v) 1 0,add_add_add_comm]
  exact (map_add_le_add L _ _).trans ((add_le_add (h u v _) (h u v _)).trans (by norm_num))

theorem one_bit_unit (hd : (∑ v, d v) = 0)
    (h : ∀ i j t, L (X i t + X j t) ≤ 1) :
    ∃ m : ℕ, Even m ∧ m ≤ Fintype.card V ∧ L (∑ v, (X v).linear (d v)) ≤ m := by
  classical
  let S := univ.filter fun v => d v () = 1
  have hv (v) : d v = if d v () = 1 then 1 else 0 := by
    funext i
    cases i
    generalize d v () = a
    fin_cases a <;> simp
  have he : (S.card : 𝔽) = 0 := by
    rw [show (S.card : 𝔽) = ∑ _ ∈ S, (1:𝔽) by simp]
    have he' := congrFun hd ()
    simp only [sum_apply,Pi.zero_apply] at he'
    rw [← he']
    simp only [S,sum_filter]
    exact sum_congr rfl fun v _ => by
      generalize d v () = a
      fin_cases a <;> simp
  have hm : Even S.card := even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp he)
  refine ⟨S.card,hm,card_le_univ _,?_⟩
  have hs : (∑ v, (X v).linear (d v)) = ∑ v : ↥S, (X v.val).linear 1 := by
    rw [sum_coe_sort S (fun v => (X v).linear 1)]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    conv_lhs => rw [hv v]
    split <;> simp
  obtain ⟨k,hk⟩ := hm
  let e : (Fin k × Bool) ≃ ↥S := Fintype.equivOfCardEq (by simp [hk,two_mul,mul_two])
  let a (i : Fin k) := (X (e (i,true)).val).linear 1 + (X (e (i,false)).val).linear 1
  have ha (P : Finset (Fin k)) : L (∑ i ∈ P, a i) ≤ ∑ _i ∈ P, (2:ℝ) := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert i P hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact (map_add_le_add L _ _).trans (add_le_add (active_pair h _ _) ih)
  rw [hs,← e.sum_comp (fun v => (X v.val).linear 1),Fintype.sum_prod_type,hk]
  simpa [Fintype.sum_bool,a,mul_two] using ha univ

/-- At each odd order, one demand bit misses the LP value for the unit metric. -/
theorem one_bit_loss [DecidableEq V] {x : V → V → ℝ} (hx : SubtourFeasible x)
    (ho : Odd (Fintype.card V)) (hd : (∑ v, d v) = 0)
    (hs : Short (fun i j => if i = j then 0 else 1) L X) :
    L (∑ v, (X v).linear (d v)) < objective (fun i j => if i = j then 0 else 1) x := by
  obtain ⟨m,hm,hle,hb⟩ := one_bit_unit hd (L := L) (X := X) fun i j t =>
    (hs i j t).trans (by by_cases h : i = j <;> simp [h])
  have hlt : m < Fintype.card V :=
    by rw [Nat.odd_iff] at ho; rw [Nat.even_iff] at hm; omega
  have he : objective (fun i j => if i = j then 0 else 1) x = Fintype.card V := by
    have ht (i j) : (if i = j then (0:ℝ) else 1) * x i j = x i j := by
      by_cases hij : i = j <;> simp [hij,hx.diag_zero]
    simp only [objective,ht,hx.row_sum,sum_const,nsmul_eq_mul,card_univ]
    ring
  rw [he]
  exact hb.trans_lt (by exact_mod_cast hlt)

#print axioms one_bit_loss

end
end RailBridge.Transport
