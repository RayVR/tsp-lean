import MarkedTransfers
import FlowBoundary
import IndependentTriple
import RainbowCharge

/-!
# Rows from balanced marks

The two tests give independent rows.
At each vertex, the first or second flow must give different values to the two marked edges.
-/

namespace RailBridge.Binary

open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [DecidableEq E] in
theorem flow_parity {q : E → ZMod 2} (hq : Flow g q) :
    Paired.Parity g (fun e => decide (q e = 1)) := by
  intro v
  rw [← ZMod.eq_zero_iff_even]
  simp only [Nat.cast_sum]
  have hsum := hq (fun u => if u = v then 1 else 0)
  rw [star_value] at hsum
  rw [← hsum]
  apply sum_congr rfl
  intro e _
  generalize q e = u
  fin_cases u <;> rfl

omit [DecidableEq E] in
theorem RealizesMarks.star {x y : E → ZMod 2} {z : V → ZMod 2}
    (hr : RealizesMarks g x y z) (a : ZMod 2) (v : V) :
    (∑ e ∈ Paired.star g v, if x e = a then y e else 0) = z v := by
  rw [← star_value]
  have h := hr a (fun u => if u = v then 1 else 0)
  simpa [ite_mul] using h

omit [DecidableEq E] in
private theorem realized_overlap {x y : E → ZMod 2} {z : V → ZMod 2}
    (hr : RealizesMarks g x y z) (v : V) :
    ((∑ e ∈ Paired.star g v, if x e = 1 ∧ y e = 1 then 1 else 0 : ℕ) : ZMod 2) = z v := by
  rw [← hr.star 1 v]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl
  intro e _
  generalize y e = q
  fin_cases q <;> simp

private theorem bit_add (p q : ZMod 2) :
    decide (p + q = 1) = (decide (p = 1) ^^ decide (q = 1)) := by
  fin_cases p <;> fin_cases q <;> decide

private theorem bit_injective (p q : ZMod 2) :
    decide (p = 1) = decide (q = 1) → p = q := by
  fin_cases p <;> fin_cases q <;> simp

variable {x y : E → ZMod 2} {z : V → ZMod 2} {s t : V} {A B : V → E}

/-- The first flow can agree on some marked pairs. -/
theorem RealizesMarks.local_rows
    (hg : Paired.Quartic g) (hx : Flow g x) (hr : RealizesMarks g x y z)
    (hm : ∀ v, x (A v) ≠ x (B v) ∨ y (A v) ≠ y (B v))
    (hs : z s = 1) (ht : z t = 0) :
    Paired.LocalTriple g s t A B (fun i e => decide (triple x y i e = 1)) ∧
    ∀ v, z v = 1 ↔ ∀ i c, ∃ e ∈ Paired.star g v, decide (triple x y i e = 1) = c := by
  classical
  let X : Fin 3 → E → Bool := fun i e => decide (triple x y i e = 1)
  have hp : ∀ i, Paired.Parity g (X i) := fun i => flow_parity (triple_flow hx hr.flow i)
  have hxor (e) : X 2 e = (X 0 e ^^ X 1 e) := bit_add _ _
  obtain ⟨w,hval,hlive,hmono,_⟩ := Paired.rainbow_charge hg hp hxor
  have h : w = z := by
    funext v
    rw [hval]
    simpa [X,triple] using (realized_overlap hr v)
  subst w
  have hiff (v : V) : z v = 1 ↔ ∀ i c, ∃ e ∈ Paired.star g v, X i e = c := by
    refine ⟨?_,hlive v⟩
    intro hv i c
    by_contra! hn
    have he : z v = 0 := hmono v ⟨i,!c,fun e he =>
      (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ (hn e he)⟩
    exact zero_ne_one (he.symm.trans hv)
  refine ⟨⟨hp,hxor,?_,(hiff s).mp hs,?_⟩,hiff⟩
  · intro v
    exact (hm v).imp (mt (bit_injective _ _)) (mt (bit_injective _ _))
  · by_contra! hn
    have he : z t = 1 := hlive t (by
      intro i c
      obtain ⟨e,he,hc⟩ := hn i (!c)
      exact ⟨e,he,(show ∀ a b : Bool, a ≠ !b → a = b by decide) _ _ hc⟩)
    exact zero_ne_one (ht.symm.trans he)

theorem TwoTransfers.rows (hh : TwoTransfers g x y)
    (hg : Paired.Quartic g) (hx : Flow g x) (hr : RealizesMarks g x y z)
    (hm : ∀ v, x (A v) ≠ x (B v) ∨ y (A v) ≠ y (B v))
    (hs : z s = 1) (ht : z t = 0) :
    ∃ X, Paired.IndependentTriple g s t A B X :=
  ⟨_,(hr.local_rows hg hx hm hs ht).1,separates_of_independent hh.connected hh.independent⟩

/-- When the first flow separates the marks, each realization of a detected set suffices. -/
theorem DetectsMarks.rows (hd : DetectsMarks g x z)
    (hg : Paired.Quartic g) (hx : Flow g x) (hb : BalancedMarks g x z)
    (hm : ∀ v, x (A v) ≠ x (B v))
    (hs : z s = 1) (ht : z t = 0) :
    ∃ X, Paired.IndependentTriple g s t A B X := by
  have he : EvenState g univ := by
    have hp : Paired.Parity g (fun _ => false) := by intro v; simp
    simpa [Paired.color] using Paired.even_color hp hg false
  obtain ⟨y,hr⟩ := hb.realize
  exact (hd.transfers hr hx he).rows hg hx hr (fun v => Or.inl (hm v)) hs ht

#print axioms RealizesMarks.local_rows
#print axioms TwoTransfers.rows
#print axioms DetectsMarks.rows

end
end RailBridge.Binary
