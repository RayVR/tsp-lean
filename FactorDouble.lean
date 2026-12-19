import ThirdConnection

/-!
# Even multiset from a 2-factor and two copies of an edge set

One copy of a 2-factor and two copies of an edge set give a connected multiset.
Each cut contains an even number of copies.
The total weight is equal to the weight of the 2-factor plus two times the weight of the edge set.
-/

namespace RailBridge.Join

open Finset

private def doubleSet {E : Type} [Fintype E] [DecidableEq E] (U F : Finset E) :
    Finset (E × Fin 3) :=
  univ.filter fun z => if z.2 = 0 then z.1 ∈ U else z.1 ∈ F

private theorem sum_doubleSet {E M : Type} [Fintype E] [DecidableEq E] [AddCommMonoid M]
    (U F : Finset E) (a : E → M) :
    (∑ z ∈ doubleSet U F, a z.1) = (∑ e ∈ U, a e) + ((∑ e ∈ F, a e) + ∑ e ∈ F, a e) := by
  unfold doubleSet
  have hfin3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [sum_filter, Fintype.sum_prod_type_right, hfin3]
  simp [sum_ite_mem]

private theorem cut_even_of_two_factor {E V : Type} [Fintype V]
    (g : E → V × V) (U : Finset E)
    (hd : ∀ q : V → ℕ, (∑ e ∈ U, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    (f : V → Bool) :
    Even (∑ e ∈ U, if f (g e).1 ≠ f (g e).2 then 1 else 0) := by
  let q : V → ℕ := fun v => if f v then 1 else 0
  have hsum :
      (∑ e ∈ U, (q (g e).1 + q (g e).2)) =
        (∑ e ∈ U, if f (g e).1 ≠ f (g e).2 then 1 else 0) +
          2 * ∑ e ∈ U, if f (g e).1 = true ∧ f (g e).2 = true then 1 else 0 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases h₁ : f (g e).1 <;> cases h₂ : f (g e).2 <;> simp [q, h₁, h₂]
  have hdeg := hd q
  refine ⟨(∑ v, q v) - ∑ e ∈ U, if f (g e).1 = true ∧ f (g e).2 = true then 1 else 0, ?_⟩
  omega

/-- One copy of `U` and two copies of `F` give a connected multiset. Each cut is even. -/
theorem double_factor {E V : Type} [Fintype E] [DecidableEq E] [Fintype V]
    (g : E → V × V) (U F : Finset E)
    (hd : ∀ q : V → ℕ, (∑ e ∈ U, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    (hc : RailBridge.Connected g (U ∪ F)) :
    ∃ T : Finset (E × Fin 3), RailBridge.Connected (fun z => g z.1) T ∧
      (∀ f : V → Bool, Even (T.filter fun z => f (g z.1).1 ≠ f (g z.1).2).card) ∧
      ∀ w : E → ℝ, (∑ z ∈ T, w z.1) = (∑ e ∈ U, w e) + 2 * ∑ e ∈ F, w e := by
  refine ⟨doubleSet U F, ?_, ?_, ?_⟩
  · intro f hf
    refine hc f fun e he => ?_
    rcases mem_union.mp he with heU | heF
    · exact hf (e, 0) (by simp [doubleSet, heU])
    · exact hf (e, 1) (by simp [doubleSet, heF])
  · intro f
    rw [card_filter, sum_doubleSet U F (fun e => if f (g e).1 ≠ f (g e).2 then 1 else 0)]
    exact (cut_even_of_two_factor g U hd f).add ⟨_, rfl⟩
  · intro w
    rw [sum_doubleSet U F w, two_mul]

#print axioms double_factor

end RailBridge.Join
