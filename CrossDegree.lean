import CrossJunction

/-!
# Degree and loop properties of `CrossJunction`

Each edge in `CrossJunction` connects two different vertices.
Each vertex has degree four.
-/

namespace RailJunction

open Finset RailBridge

theorem cross_loopless (e : Link) : (cross e).1 ≠ (cross e).2 := by
  rcases e with ⟨b, e⟩ | ⟨b, c⟩
  · cases h : isGate e
    · simp only [cross, h, Bool.false_eq_true, ↓reduceIte, liftV, ne_eq, Sum.inl.injEq,
        Prod.mk.injEq, true_and]
      exact loopless e
    · simp [cross, h, liftV]
  · simp [cross, liftV]

private theorem region_sum (F : City → ℕ) (b : Bool) :
    (∑ e : E, (F (cross (liftE b e)).1 + F (cross (liftE b e)).2)) + 2 * F (liftV b 9) =
      4 * (∑ v : V, F (liftV b v)) + 2 * F (Sum.inr false) := by
  let S : Finset E := {gate false, gate true}
  have hne : gate false ≠ gate true := by decide
  have hcompl :
      ∑ e ∈ Sᶜ, (F (cross (liftE b e)).1 + F (cross (liftE b e)).2) =
        ∑ e ∈ Sᶜ, (F (liftV b (ends e).1) + F (liftV b (ends e).2)) := by
    refine sum_congr rfl fun e he => ?_
    have hg : isGate e = false := by
      simp only [S, mem_compl, mem_insert, mem_singleton, not_or] at he
      simp [isGate, he.1, he.2]
    simp [cross, liftE, hg]
  have hS_new :
      ∑ e ∈ S, (F (cross (liftE b e)).1 + F (cross (liftE b e)).2) =
        2 * F (liftV b 0) + 2 * F (Sum.inr false) := by
    simp only [S, sum_pair hne]
    have hf : isGate (gate false) = true := by decide
    have ht : isGate (gate true) = true := by decide
    simp only [liftE, cross, hf, ht, ↓reduceIte]
    ring
  have hS_old :
      ∑ e ∈ S, (F (liftV b (ends e).1) + F (liftV b (ends e).2)) =
        2 * F (liftV b 0) + 2 * F (liftV b 9) := by
    simp only [S, sum_pair hne]
    have hf : ends (gate false) = (0, 9) := gate_ends (by decide)
    have ht : ends (gate true) = (0, 9) := gate_ends (by decide)
    simp only [hf, ht]
    ring
  have hreg := regular (fun v => F (liftV b v))
  have h1 := (sum_add_sum_compl S
    (fun e => F (cross (liftE b e)).1 + F (cross (liftE b e)).2)).symm
  have h2 := (sum_add_sum_compl S
    (fun e => F (liftV b (ends e).1) + F (liftV b (ends e).2))).symm
  rw [h1, hS_new, hcompl]
  rw [h2, hS_old] at hreg
  linarith

theorem cross_regular (F : City → ℕ) :
    (∑ e, (F (cross e).1 + F (cross e).2)) = 4 * ∑ v, F v := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hbool : ∀ b : Bool,
      (∑ e : E, (F (cross (Sum.inl (b, e))).1 + F (cross (Sum.inl (b, e))).2)) +
        ∑ c : Bool, (F (cross (Sum.inr (b, c))).1 + F (cross (Sum.inr (b, c))).2) =
      4 * (∑ v : V, F (liftV b v)) + 2 * F (Sum.inr false) + 2 * F (Sum.inr true) := by
    intro b
    have hadd :
        ∑ c : Bool, (F (cross (Sum.inr (b, c))).1 + F (cross (Sum.inr (b, c))).2) =
          2 * F (liftV b 9) + 2 * F (Sum.inr true) := by
      simp only [Fintype.sum_bool, cross]
      ring
    rw [hadd]
    have hreg := region_sum F b
    change (∑ e : E, (F (cross (liftE b e)).1 + F (cross (liftE b e)).2)) +
        (2 * F (liftV b 9) + 2 * F (Sum.inr true)) = _
    linarith
  rw [← sum_add_distrib]
  simp_rw [hbool]
  simp only [Fintype.sum_bool, liftV]
  ring

#print axioms cross_loopless
#print axioms cross_regular

end RailJunction
