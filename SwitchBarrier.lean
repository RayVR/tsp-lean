import PairSwitch
import CycleMidpoint.Blocks

/-!
# A lower bound for every even change through the comparison

The ordinary price tests supply a distribution for the pairs that
keep their agreement bit. The third copy can separate the comparison.
Only positive coefficients on changed pairs can then increase the cost.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {e f : E} {r : Fin 4 → E}
    {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ} {K T : Finset E}
    {δ l : ℝ} {Y : E → Bool}

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem even_spans (h : EvenState g K) (q : E) : Spans g (K.erase q) K := by
  intro a ha i hi
  have hz := h (fun v => if a v then 1 else 0)
  by_cases he : i = q
  · subst q
    rw [sum_eq_single_of_mem i hi] at hz
    · revert hz
      generalize a (g i).1 = b
      generalize a (g i).2 = c
      cases b <;> cases c <;> decide
    intro d hd hn
    rw [ha d (mem_erase.mpr ⟨hn,hd⟩)]
    exact (show ∀ x : ZMod 2, x+x=0 by decide) _
  exact ha i (mem_erase.mpr ⟨he,hi⟩)

variable (h : TestFloor g u r s w (fun d => (∑ v, C v d) +
    l * (2 - 3 * diff (d e) (d f))) δ)
    (P : PairCharges g u C) (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hY : Parity g Y) (ho : ∀ d, d ∉ K → Y d = false)
    (hm : ∀ v, ∃ m : Fin 3, ∀ j, j ≠ m → Y (P.d v 0) = Y (P.d v j.succ) → P.a v j ≤ 0)
    (ht : T ⊆ K) (hs : Spans g T K)
include h P hp hg hr hi hK hY ho hm ht hs

/-- A common set that spans the region suffices for the last two copies.
The third copy can use a different orientation in each row. -/
theorem TestFloor.switch_barrier {A : ℝ}
    (ha : ∀ y, Parity g y → ∃ z, (z = y ∨ z = fun d => y d ^^ Y d) ∧
      P.changed Y z + (if Y e = Y f then l * (2 - 3 * diff (y e) (y f))
        else if z e = z f then l else 0) ≤ A) :
    δ + 2/3 * (∑ d ∈ K, w d) ≤ 4 * (∑ d ∈ T, w d) + A := by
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
theorem TestFloor.switch_positive (hef : Y e ≠ Y f) :
    δ + 2/3 * (∑ d ∈ K, w d) ≤ 4 * (∑ d ∈ T, w d) +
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

/-- With one copy of each orientation, the signed sum replaces
the sum of the positive coefficients. The comparison contributes once. -/
theorem TestFloor.switch_signed (hef : Y e ≠ Y f) :
    6 * δ + 3 * (∑ d ∈ K, w d) ≤ 18 * (∑ d ∈ T, w d) +
      (∑ v, (C v (fun _ => false) - C v Y)) + 3 * l := by
  obtain ⟨J,hJ,a,y,F,b,hc⟩ := P.affordable hp hg hr hi s hm
  let c z := (∑ v, C v z) + l * (2 - 3 * diff (z e) (z f))
  let z (i) (d) := y i d ^^ Y d
  have hor (i d) (hd : d ∉ K) : z i d = y i d := by simp [z,ho d hd]
  have hnew := h.rebuild b hi hK (z := z) (fun i => (b.even i).xor hY)
    hor (T := fun _ => T) (fun _ => ht)
    (fun _ _ _ hb => hs _ fun d hd => hb d (mem_union_left _ hd))
  rw [← sum_mul,b.mass.2,one_mul] at hnew
  have he (i) : 3 * (c (y i) + c (z i)) =
      6 * P.retained Y (y i) + ((∑ v, (C v (fun _ => false) - C v Y)) + 3 * l) := by
    have hb : diff (y i e) (y i f) + diff (y i e ^^ Y e) (y i f ^^ Y f) = 1 := by
      revert hef
      generalize y i e = w
      generalize y i f = x
      generalize Y e = u
      generalize Y f = v
      cases w <;> cases x <;> cases u <;> cases v <;> norm_num [diff]
    unfold c z
    linarith only [P.two_prices hY (b.even i),congrArg (l * ·) hb]
  have hsum := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ => congrArg (a i * ·) (he i)
  simp only [mul_add,sum_add_distrib,mul_left_comm (a _) (3:ℝ),mul_left_comm (a _) (6:ℝ),
    ← mul_sum,← sum_mul,b.mass.2,one_mul] at hsum
  unfold c at hsum
  linarith only [hc,h.charge_gap b,hnew,hsum]

#print axioms TestFloor.switch_signed
#print axioms TestFloor.switch_barrier
#print axioms TestFloor.switch_positive

end
end RailBridge.Paired
