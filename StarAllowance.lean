import EdgeIsolation

/-!
# Missing colors at nonroot vertices

The edge rank test gives a limit for the sum of monochromatic probabilities.
A monochromatic root increases that limit by at most its own probability.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → Option V × Option V} {x : I → E → Bool} {p : I → ℝ} {r : V}
    {e : Fin 4 → E}

omit [Fintype V] [Fintype I] in
private theorem absent_ports (he : Ports g e) (i : I) (c : Bool)
    (hm : ∀ v, ∀ d ∈ star g (some v), x i d ≠ c) :
    cutState (x i ∘ e) = 0 ∧ x i (e 0) ≠ c := by
  have ha (j : Fin 4) : x i (e j) ≠ c := by
    have h : e j ∈ star g none := by rw [← he.2]; exact mem_image_of_mem _ (mem_univ _)
    rcases hge : g (e j) with ⟨_|u,_|v⟩ <;> simp [star,hge] at h
    · exact hm v (e j) (by simp [star,hge])
    · exact hm u (e j) (by simp [star,hge])
  have hb (j : Fin 4) : x i (e j) = x i (e 0) :=
    (show ∀ a b t : Bool, a ≠ t → b ≠ t → a = b by decide) _ _ _ (ha j) (ha 0)
  exact ⟨by simp [cutState,Function.comp_apply,hb 1,hb 2],ha 0⟩

/-- Sum the missing colors before root deletion.
For graph order N, the edge test has 2N−2 nonloop edges. -/
theorem EdgeRank.star_allowance (hg : Quartic g) (he : Ports g e)
    (hp : ∀ i, 0 ≤ p i) (hr : EdgeRank (interior g r) p x) :
    (∑ v, ∑ j : I × Bool, if ∀ d ∈ star g (some v), x j.1 d ≠ j.2
      then p j.1 else 0) ≤
    ((Fintype.card V : ℝ) - 1) / 3 + ∑ i, if cutState (x i ∘ e) = 0 then p i else 0 := by
  letI : Nonempty V := ⟨r⟩
  let P := univ.filter fun d => (interior g r d).1 ≠ (interior g r d).2
  let A (j : I × Bool) := univ.filter fun v => ∀ d ∈ star g (some v), x j.1 d ≠ j.2
  have h := isolation_budget (A := A) (g := interior g r)
    (S := fun j : I × Bool => color (x j.1) j.2) (p := fun j => p j.1) (b := fun _ => 1/6)
    hr (fun j => hp j.1) P (fun j => incident_color g r (x j.1) j.2)
    (fun d hd => by simpa [P] using hd)
  have heq : (∑ _d ∈ P, (1:ℝ)/6) = ((Fintype.card V : ℝ) - 1)/3 := by
    have hP : (P.card : ℝ) + 2 = 2 * (Fintype.card V : ℝ) := by
      exact_mod_cast interior_nonloops hg r
    rw [sum_const,nsmul_eq_mul]
    linarith
  have hle : (∑ j, if A j = univ then p j.1 else 0) ≤
      ∑ i, if cutState (x i ∘ e) = 0 then p i else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    have ha (c : Bool) (hm : A (i,c) = univ) : cutState (x i ∘ e) = 0 ∧ x i (e 0) ≠ c :=
      absent_ports he i c (fun v => (mem_filter.mp (show v ∈ A (i,c) by rw [hm]; simp)).2)
    rw [Fintype.sum_bool]
    by_cases ht : A (i,true) = univ
    · have hf : A (i,false) ≠ univ := by
        intro hf
        cases hx : x i (e 0) with
        | true => exact (ha true ht).2 hx
        | false => exact (ha false hf).2 hx
      simp [ht,hf,(ha true ht).1]
    rw [if_neg ht,zero_add]
    split
    · next hf => simp [(ha false hf).1]
    · split <;> first | exact hp i | exact le_rfl
  rw [heq] at h
  simpa only [A,mem_filter,mem_univ,true_and] using h.trans (add_le_add_left hle _)

#print axioms EdgeRank.star_allowance
end
end RailBridge.Paired

namespace RailBridge.Paired
open Finset
noncomputable section

variable {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → Option V × Option V} {x : I → E → Bool} {p : I → ℝ} {r : V}
    {e : Fin 4 → E}

omit [Fintype V] in
theorem missing_color_sum (v : V) {a : E} (ha : a ∈ star g (some v)) :
    (∑ j : I × Bool, if ∀ d ∈ star g (some v), x j.1 d ≠ j.2 then p j.1 else 0) =
    ∑ i, if ∀ d ∈ star g (some v), x i d = x i a then p i else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have hh (c : Bool) :
      (∀ d ∈ star g (some v), x i d ≠ c) ↔
        x i a ≠ c ∧ ∀ d ∈ star g (some v), x i d = x i a := by
    constructor
    · exact fun h => ⟨h a ha,fun d hd => (show ∀ u w k : Bool, u ≠ k → w ≠ k → u = w by
        decide) _ _ _ (h d hd) (h a ha)⟩
    · rintro ⟨h,ht⟩ d hd
      rwa [ht d hd]
  rw [Fintype.sum_bool]
  simp only [hh]
  cases h : x i a <;> simp

/-- For pairs with separation at most two thirds, sum the probabilities of agreement on stars with two colors.
Add the probability of a monochromatic root. The result is one third or more. -/
theorem EdgeRank.marked_splits (hg : Quartic g) (he : Ports g e)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hr : EdgeRank (interior g r) p x)
    (A B : V → E) (ha : ∀ v, A v ∈ star g (some v))
    (hs : ∀ v, sep p x (A v) (B v) ≤ 2/3) :
    1/3 ≤ (∑ i, if cutState (x i ∘ e) = 0 then p i else 0) +
      ∑ v, ∑ i, if x i (A v) = x i (B v) ∧ ¬ ∀ d ∈ star g (some v), x i d = x i (A v)
        then p i else 0 := by
  have h := hr.star_allowance hg he hp
  have hv (v : V) :
      1/3 ≤ (∑ j : I × Bool, if ∀ d ∈ star g (some v), x j.1 d ≠ j.2 then p j.1 else 0) +
        ∑ i, if x i (A v) = x i (B v) ∧ ¬ ∀ d ∈ star g (some v), x i d = x i (A v)
          then p i else 0 := by
    rw [missing_color_sum v (ha v), ← sum_add_distrib]
    suffices ∑ i, p i - sep p x (A v) (B v) ≤
        ∑ i, ((if ∀ d ∈ star g (some v), x i d = x i (A v) then p i else 0) +
          if x i (A v) = x i (B v) ∧ ¬ ∀ d ∈ star g (some v), x i d = x i (A v)
          then p i else 0) by
      linarith [hs v]
    unfold sep rate
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hm : ∀ d ∈ star g (some v), x i d = x i (A v)
    · rw [if_pos hm, if_neg (fun h' => h'.2 hm), add_zero]
      exact sub_le_self _ (mul_nonneg (hp i) (by unfold diff; split <;> norm_num))
    rw [if_neg hm,zero_add]
    by_cases he' : x i (A v) = x i (B v)
    · rw [if_pos (And.intro he' hm),diff,if_pos he',mul_zero,sub_zero]
    · rw [if_neg (fun h' => he' h'.1),diff,if_neg he',mul_one,sub_self]
  have htot := sum_le_sum (s := univ) fun v _ => hv v
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib] at htot
  linarith only [htot,h]

#print axioms missing_color_sum
#print axioms EdgeRank.marked_splits
end
end RailBridge.Paired
