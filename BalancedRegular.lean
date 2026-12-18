import GraphBoundary
import OrientHall

/-!
# A balanced orientation of a regular multigraph

The two endpoint sums are equal. Each one has half of the total degree.
-/

namespace RailBridge.Join

open Finset EvenComplements DirectedGap

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {h : ℕ}

omit [DecidableEq E] in
private theorem same_sum (d : E → V × V) (hs : ∀ e, SameEnds (d e) (g e))
    (hf : ∀ f : V → Bool, flux d (fun _ => 1) f = 0)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = (h + h) * ∑ v, q v)
    (q : V → ℕ) :
    (∑ e, q (d e).1) = h * ∑ v, q v ∧ (∑ e, q (d e).2) = h * ∑ v, q v := by
  have hv (v : V) :
      (∑ e, if (d e).1 = v then (1 : ℕ) else 0) =
        ∑ e, if (d e).2 = v then 1 else 0 := by
    have hz := hf (fun x => decide (x = v))
    simp only [flux, Nat.cast_one, one_mul, decide_eq_true_eq, sum_sub_distrib,
      sub_eq_zero] at hz
    exact_mod_cast hz
  have eq : (∑ e, q (d e).1) = ∑ e, q (d e).2 := by
    calc
      _ = ∑ v, (∑ e, if (d e).1 = v then 1 else 0) * q v := by
        simp only [sum_mul, ite_mul, one_mul, zero_mul]
        rw [sum_comm]
        simp
      _ = ∑ v, (∑ e, if (d e).2 = v then 1 else 0) * q v := by simp_rw [hv]
      _ = _ := by
        simp only [sum_mul, ite_mul, one_mul, zero_mul]
        rw [sum_comm]
        simp
  have tot : (∑ e, q (d e).1) + (∑ e, q (d e).2) = (h + h) * ∑ v, q v := by
    rw [← sum_add_distrib, ← hd q]
    apply sum_congr rfl
    intro e _
    rcases hs e with he|he <;> simp [he, add_comm]
  rw [add_mul] at tot
  omega

theorem regular_orientation [Nonempty V] (hh : 0 < h)
    (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = (h + h) * ∑ v, q v)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → h + h ≤ boundary g f) :
    ∃ d : E → V × V, (∀ e, SameEnds (d e) (g e)) ∧
      ∀ q : V → ℕ, (∑ e, q (d e).1) = h * ∑ v, q v ∧
        (∑ e, q (d e).2) = h * ∑ v, q v := by
  have hcard (v : V) : (univ.filter fun e => Incident g e v).card = h + h := by
    let q := fun x : V => if x = v then 1 else 0
    have he := hd q
    have hq : ∑ i, q i = 1 := by simp [q]
    rw [hq, mul_one] at he
    rw [card_filter, ← he]
    apply sum_congr rfl
    intro e _
    have ht := hg e
    by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v <;>
      simp_all [q, Incident, eq_comm]
  haveI : Nonempty E := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨e, _⟩ := card_pos.mp (show 0 < (univ.filter fun e => Incident g e v).card by
      rw [hcard]; omega)
    exact ⟨e⟩
  have conn (f : V → Bool) (hf : PathSubtour.Nonconstant f) :
      ∃ e, f (g e).1 ≠ f (g e).2 := by
    by_contra! hzero
    have ht := hc f hf
    simp [boundary, jump, hzero] at ht
    omega
  obtain ⟨d, hs, hf⟩ := spanning_orientation_of_even_degrees g hg
    (fun v => ⟨h, hcard v⟩) conn
  exact ⟨d, hs, same_sum d hs hf.1 hd⟩

#print axioms regular_orientation

end
end RailBridge.Join
