import SwitchBarrier
import CycleMidpoint.Signs

/-!
# The price of a path between the ends of the compared edge

Split a vertex into two pairs at its positive coefficient.
A path can use the two halves together at specified vertices.
The prices of these vertices and of the path edges must pay
for the gap and part of the price of the compared edge.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {e f : E} {r : Fin 4 → E}
    {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ} {K T : Finset E}
    {δ l : ℝ} {B : Finset V}

/-- A path together with an edge between its ends contains an even
edge set through that edge. -/
theorem Spans.even_through (hs : Spans g T {f}) (hf : f ∉ T) :
    ∃ A ⊆ T, EvenState g (insert f A) := by
  let z (v) : ZMod 2 := (if v = (g f).1 then 1 else 0) + (if v = (g f).2 then 1 else 0)
  have hz (b : V → ZMod 2) : (∑ v, z v * b v) = b (g f).1 + b (g f).2 := by
    simp [z,add_mul,sum_add_distrib]
  obtain ⟨A,hA,ha⟩ := exists_marked_subset (g := g) (C := T) z (by
    intro b hb
    have he := hs (fun v => decide (b v = 0)) (fun d hd => by
      dsimp only
      rw [sub_eq_zero.mp (hb d hd)]) f (mem_singleton_self _)
    rw [hz]
    dsimp only at he
    revert he
    generalize b (g f).1 = a
    generalize b (g f).2 = c
    fin_cases a <;> fin_cases c <;> decide)
  refine ⟨A,hA,fun b => ?_⟩
  rw [sum_insert (mt (@hA f) hf),ha b,hz,CharTwo.add_self_eq_zero]

namespace PairCharges
variable (P : PairCharges g u C)

/-- Keep each vertex of B intact. Split each other vertex at its mark. -/
def split (m : V → Fin 3) (B : Finset V) (d : E) : (V × Bool) × (V × Bool) :=
  let endAt v := (v,decide (v ∉ B ∧ (d = P.d v 0 ∨ d = P.d v (m v).succ)))
  (endAt (g d).1,endAt (g d).2)

omit [Fintype V] in
theorem split_star {m : V → Fin 3} {v : V} (hv : v ∉ B) :
    star (P.split m B) (v,true) = {P.d v 0, P.d v (m v).succ} := by
  have hw (i) : P.d v i ∈ star g v := (P.star_eq v) ▸ mem_image_of_mem _ (mem_univ i)
  ext d
  have he (t : V) :
      ((t, decide (t ∉ B ∧ (d = P.d t 0 ∨ d = P.d t (m t).succ))) =
        (v,true)) ↔ t = v ∧ (d = P.d v 0 ∨ d = P.d v (m v).succ) := by
    by_cases ht : t = v <;> simp [ht,hv]
  by_cases hd : d = P.d v 0 ∨ d = P.d v (m v).succ
  · have hh : d ∈ star g v := hd.elim (fun h => h.symm ▸ hw 0) (fun h => h.symm ▸ hw _)
    simpa only [star,mem_filter,split,he,hd,and_true,mem_insert,mem_singleton,iff_true] using hh
  simp only [star,split,he,hd,and_false,mem_filter,mem_insert,mem_singleton,ne_eq,
    not_true_eq_false,and_false]

omit [Fintype V] in
theorem split_even {m : V → Fin 3} (h : EvenState (P.split m B) K) :
    EvenState g K ∧ Parity g (fun d => decide (d ∈ K)) ∧
    ∀ v, v ∉ B → (P.d v 0 ∈ K ↔ P.d v (m v).succ ∈ K) := by
  have he : EvenState g K := fun b => h (b ∘ Prod.fst)
  refine ⟨he,fun v => ?_,fun v hv => ?_⟩
  · have ha := degree_even he v
    rw [inter_comm,← filter_mem_eq_inter,card_filter] at ha
    convert ha using 1
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : d ∈ K <;> simp [hd]
  have ha := degree_even h (v,true)
  rw [P.split_star hv,inter_comm,← filter_mem_eq_inter,card_filter,
    sum_pair ((P.inj v).ne (Fin.succ_ne_zero _).symm)] at ha
  split_ifs at ha <;> simp_all [Nat.even_iff]

/-- Only the positive marks that can change contribute to this bound. -/
theorem change_cap {m : V → Fin 3} (hm : ∀ v j, j ≠ m v → P.a v j ≤ 0)
    {Y : E → Bool} (hY : ∀ v, v ∉ B → Y (P.d v 0) = Y (P.d v (m v).succ)) :
    (∑ v, ∑ j : Fin 3, if Y (P.d v 0) = Y (P.d v j.succ) then (0:ℝ)
      else max 0 (P.a v j)) ≤ ∑ v ∈ B, max 0 (P.a v (m v)) := by
  rw [← univ_inter B,← filter_mem_eq_inter,sum_filter]
  refine sum_le_sum fun v _ => ?_
  rw [sum_eq_single_of_mem (m v) (mem_univ _)]
  · by_cases hv : v ∈ B
    · simp only [if_pos hv]
      split
      · exact le_max_left _ _
      exact le_rfl
    rw [if_neg hv,if_pos (hY v hv)]
  intro j _ hj
  simp [max_eq_left (hm v j hj)]

end PairCharges

variable (h : TestFloor g u r s w (fun d => (∑ v, C v d) +
    l * (2 - 3 * diff (d e) (d f))) δ)
    (P : PairCharges g u C) (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (he : e ∈ star g u) (hf : (g f).1 ≠ u ∧ (g f).2 ≠ u)
    {m : V → Fin 3} (hm : ∀ v j, j ≠ m v → P.a v j ≤ 0)
include h P hp hg hr hi he hf hm

/-- A path in the split graph gives a bound for the same prices
that certify failure. One set of edges can contain several paths. -/
theorem TestFloor.path_price
    (ho : ∀ d ∈ T, (g d).1 ≠ u ∧ (g d).2 ≠ u) (hne : f ∉ T)
    (hs : Spans (P.split m B) T {f}) :
    δ + 2/3 * w f ≤
      10/3 * (∑ d ∈ T, w d) + ∑ v ∈ B, max 0 (P.a v (m v)) := by
  obtain ⟨A,hA,ha⟩ := hs.even_through hne
  let Y (d) := decide (d ∈ insert f A)
  obtain ⟨hev,hY,hm'⟩ := P.split_even ha
  have hK (d) (hd : d ∈ insert f A) : (g d).1 ≠ u ∧ (g d).2 ≠ u :=
    (mem_insert.mp hd).elim (fun he => he.symm ▸ hf) (fun h => ho d (hA h))
  have he' : e ∉ insert f A := by
    intro hh
    simp [star,(hK e hh).1,(hK e hh).2] at he
  have hfa : f ∉ A := mt (@hA f) hne
  have hcol : color Y true = insert f A := by ext; simp [Y,color]
  have hh := (h.switch_prices P hp hg hr hi hK hY hcol
    (fun v => ⟨m v,fun j hj _ => hm v j hj⟩) (by simp [Y,he']) (mem_insert_self f A)
    (L := 0) (.inl rfl)).1
  rw [erase_insert hfa] at hh
  have ha' := P.change_cap (Y := Y) (B := B) hm (fun v hv => by simp only [Y,hm' v hv])
  rw [sub_zero,sub_zero,abs_of_nonneg (h.nonneg f)] at hh
  unfold Y at ha'
  linarith only [hh,ha',sum_le_sum_of_subset_of_nonneg hA (fun d _ _ => h.nonneg d)]

#print axioms TestFloor.path_price
#print axioms Spans.even_through
#print axioms PairCharges.split_even
#print axioms PairCharges.change_cap

end
end RailBridge.Paired
