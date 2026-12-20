import PortSplice

/-!
# The two ports of a splice

The two boundary edges on one shore have distinct vertices.
A vertex with zero charge can give two units to its boundary port.
-/

namespace RailBridge.Ports
open Finset

variable {P J : Type} [DecidableEq P]
  {A : Finset P} {v t : P → P} {M : J → Finset P} {r x y : P}

theorem Frame.separate (h : Frame A v t M) {f : P → Bool}
    (ho : out A v t f = {x,y}) (hne : x ≠ y) : v x ≠ v y := by
  have hx : x ∈ A := (mem_filter.mp (show x ∈ out A v t f by simp [ho])).1
  have hy : y ∈ A := (mem_filter.mp (show y ∈ out A v t f by simp [ho])).1
  obtain ⟨j, hxj⟩ := h.touch x hx
  exact fun he => hne (h.unique j x hx y hy hxj ((h.pair_mark f ho j).mp hxj) he)

/-- Give two units to the port at a vertex with zero charge. -/
theorem add_charge {a : P → ℕ}
    (ht : ∀ u, ∑ p ∈ A.filter (fun p => v p = u), a p ≤ 3)
    (hz : ∀ p ∈ A, v p = v x → a p = 0) (u : P) :
    ∑ p ∈ A.filter (fun p => v p = u), (if p = x then 2 else a p) ≤ 3 := by
  by_cases hu : u = v x
  · subst u
    have hzero (p) (hp : p ∈ A.filter fun p => v p = v x) :
        (if p = x then 2 else a p) = (if p = x then 2 else 0 : ℕ) := by
      rw [hz p (mem_filter.mp hp).1 (mem_filter.mp hp).2]
    rw [sum_congr rfl hzero, sum_ite_eq']
    split <;> decide
  · refine le_trans (le_of_eq <| sum_congr rfl ?_) (ht u)
    intro p hp
    exact if_neg fun e => hu ((mem_filter.mp hp).2.symm.trans (congrArg v e))

/-- Calculate the total on each shore. -/
theorem total_paste {a b : P → ℕ} {f : P → Bool}
    (ha : ∀ u, ∑ p ∈ (A.filter fun p => f (v p) = true).filter (fun p => v p = u), a p ≤ 3)
    (hb : ∀ u, ∑ p ∈ (A.filter fun p => (!f (v p)) = true).filter (fun p => v p = u), b p ≤ 3)
    (u : P) :
    ∑ p ∈ A.filter (fun p => v p = u), (if f (v p) then a p else b p) ≤ 3 := by
  have eq (p) (hp : p ∈ A.filter fun p => v p = u) :
      (if f (v p) then a p else b p) = (if f u then a p else b p) := by
    rw [(mem_filter.mp hp).2]
  rw [sum_congr rfl eq]
  cases e : f u
  · have hs : (A.filter fun p => (!f (v p)) = true).filter (fun p => v p = u) =
        A.filter fun p => v p = u := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1, by simp [h.2,e]⟩,h.2⟩⟩
    simpa only [hs, Bool.false_eq_true, if_false] using hb u
  · have hs : (A.filter fun p => f (v p) = true).filter (fun p => v p = u) =
        A.filter fun p => v p = u := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1, by rw [h.2,e]⟩,h.2⟩⟩
    simpa only [hs, if_true] using ha u

theorem cost_paste {a b : P → ℕ} (f : P → Bool) (z : P → P) :
    cost A v t (fun p => if f (v p) then a p else b p) z =
      cost (A.filter fun p => f (v p) = true) v t a z +
      cost (A.filter fun p => (!f (v p)) = true) v t b z := by
  unfold cost
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  cases e : f (v p) <;> simp [e]

end RailBridge.Ports
