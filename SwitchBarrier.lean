import PairSwitch

/-!
# A lower bound for every even change through the comparison

The ordinary price tests supply a distribution for the pairs that
keep their agreement bit. The third copy can separate the comparison.
Only positive coefficients on changed pairs can then increase the cost.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u : V} {e f : E} {r : Fin 4 → E}
    {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ} {K T : Finset E}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ l : ℝ} {Y : E → Bool}

variable (h : BalancedTest g u r s w (fun d => (∑ v, C v d) +
    l * (2 - 3 * diff (d e) (d f))) ρ p x H)
    (P : PairCharges g u C) (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hY : Parity g Y) (ho : ∀ d, d ∉ K → Y d = false)
    (hm : ∀ v, ∃ m : Fin 3, ∀ j, j ≠ m → Y (P.d v 0) = Y (P.d v j.succ) → P.a v j ≤ 0)
    (ht : T ⊆ K) (hs : Spans g T K)
include h P hp hg hr hi hK hY ho hm ht hs

/-- A common set that spans the region suffices for the last two copies.
The third copy can use a different orientation in each row. -/
theorem BalancedTest.switch_barrier {A : ℝ}
    (ha : ∀ y, Parity g y → ∃ z, (z = y ∨ z = fun d => y d ^^ Y d) ∧
      P.changed Y z + (if Y e = Y f then l * (2 - 3 * diff (y e) (y f))
        else if z e = z f then l else 0) ≤ A) :
    6 * ρ - 1 + 2/3 * (∑ d ∈ K, w d) ≤ 4 * (∑ d ∈ T, w d) + A := by
  obtain ⟨J,hJ,a,y,F,b,hc⟩ := P.affordable hp hg hr hi s hm
  choose z hz ha using fun i => ha (y i) (b.even i)
  have hspan (D : Finset E) : Spans g (T ∪ D) K :=
    fun b hb => hs b fun d hd => hb d (mem_union_left _ hd)
  have hh := h.switch_cost b P hi hK hY ho hc hz (T := fun _ => T) (fun _ => ht)
    (fun _ _ => hspan _) (U := fun _ => T) (fun _ => ht) (fun _ _ => hspan _)
  have hm := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (ha i) (b.mass.1 i)
  rw [← sum_mul,b.mass.2,one_mul] at hm
  rw [← sum_mul,b.mass.2,one_mul] at hh
  linarith only [hh,hm]

/-- With opposite comparison bits, an upper bound on the positive
coefficients of the changed pairs gives a bound on the repair gap. -/
theorem BalancedTest.switch_positive (hef : Y e ≠ Y f) :
    6 * ρ - 1 + 2/3 * (∑ d ∈ K, w d) ≤ 4 * (∑ d ∈ T, w d) +
      ∑ v, ∑ j : Fin 3, if Y (P.d v 0) = Y (P.d v j.succ) then 0 else max 0 (P.a v j) := by
  apply h.switch_barrier P hp hg hr hi hK hY ho hm ht hs
  intro y _
  obtain ⟨z,hz,hne⟩ : ∃ z, (z = y ∨ z = fun d => y d ^^ Y d) ∧ z e ≠ z f := by
    by_cases he : y e = y f
    · refine ⟨_,.inr rfl,?_⟩
      simpa [he] using hef
    exact ⟨y,.inl rfl,he⟩
  refine ⟨z,hz,?_⟩
  rw [if_neg hef,if_neg hne,add_zero]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  split
  · exact le_max_right _ _
  exact le_max_left _ _

#print axioms BalancedTest.switch_barrier
#print axioms BalancedTest.switch_positive

end
end RailBridge.Paired
