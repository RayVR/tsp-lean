import MarkIncidence
import MarkedRows

/-!
# Propagation from connected marked components

A local edge rule propagates a fixed value from the marked vertices.
Realized marks supply the local rule for the second binary flow.
-/

namespace RailBridge.Binary

open Finset

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

private theorem zmod_two_eq_of_zero_test {a b : ZMod 2}
    (h : decide (a = 0) = decide (b = 0)) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

omit [DecidableEq E] in
/-- A local edge rule propagates the marked value to each active vertex. -/
theorem rainbow_reach {x p : E → ZMod 2} {z u : V → ZMod 2}
    (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hc : Connected (incidence g x) (univ.filter fun v => z v = 1))
    (hp : ∀ v, z v = 0 → ∀ e ∈ Paired.star g v, ∀ f ∈ Paired.star g v,
      x e = x f → p e = p f)
    {a c : ZMod 2} (hu : OnParts g p a u) (hmark : ∀ v, z v = 1 → u v = c) :
    ∀ v, (∃ e ∈ Paired.star g v, p e = a) → u v = c := by
  intro v hv
  obtain ⟨d, hdv, hdp⟩ := hv
  let b := x d
  let Active (q : V) := ∃ e ∈ Paired.star g q, x e = b ∧ p e = a
  let w : V → ZMod 2 := fun q => if Active q then u q else c
  have hedge_first (e : E) : e ∈ Paired.star g (g e).1 := by
    simp [Paired.star, hloop e, (hloop e).symm]
  have hedge_second (e : E) : e ∈ Paired.star g (g e).2 := by
    simp [Paired.star, hloop e, (hloop e).symm]
  have hw_eq (e : E) (he : x e = b) (q : V) (heq : e ∈ Paired.star g q)
      (hne : p e ≠ a) : w q = c := by
    by_cases hactive : Active q
    · obtain ⟨f, hfq, hfx, hfp⟩ := hactive
      have hz : z q ≠ 0 := by
        intro hz
        have hpe := hp q hz e heq f hfq (he.trans hfx.symm)
        exact hne (hpe.trans hfp)
      have hz1 : z q = 1 := by
        have hz01 : z q = 0 ∨ z q = 1 :=
          (show ∀ d : ZMod 2, d = 0 ∨ d = 1 by decide) _
        rcases hz01 with h0 | h1
        · exact (hz h0).elim
        · exact h1
      have hactive' : Active q := ⟨f, hfq, hfx, hfp⟩
      simp [w, hactive', hmark q hz1]
    · simp [w, hactive]
  have hw : OnParts g x b w := by
    intro e he
    by_cases hpa : p e = a
    · have h1 : Active (g e).1 := ⟨e, hedge_first e, he, hpa⟩
      have h2 : Active (g e).2 := ⟨e, hedge_second e, he, hpa⟩
      rw [Binary.diff, sub_eq_zero]
      simpa [w, h1, h2] using sub_eq_zero.mp (hu e hpa)
    · rw [Binary.diff, sub_eq_zero]
      exact (hw_eq e he _ (hedge_first e) hpa).trans
        (hw_eq e he _ (hedge_second e) hpa).symm
  have hmarked (q : V) (hq : z q = 1) : w q = c := by
    by_cases hactive : Active q
    · simp [w, hactive, hmark q hq]
    · simp [w, hactive]
  have connected_ends (r : CycleNode g x → ZMod 2)
      (hr : ∀ q, z q = 1 →
        r (incidence g x q).1 = r (incidence g x q).2) (q : V) :
      r (incidence g x q).1 = r (incidence g x q).2 := by
    apply zmod_two_eq_of_zero_test
    apply hc (fun n => decide (r n = 0))
    · intro k hk
      exact congrArg (fun d => decide (d = 0)) (hr k (mem_filter.mp hk).2)
  have hconstParts (d : ZMod 2) : OnParts g x d (fun _ => c) := by
    intro e _
    simp [Binary.diff]
  have hwv : w v = c := by
    have hb : b = 0 ∨ b = 1 := by
      generalize hbd : b = d
      fin_cases d <;> simp_all
    rcases hb with hb | hb
    · have hw0 : OnParts g x 0 w := by simpa [hb] using hw
      obtain ⟨r, hr⟩ := incidence_labels hw0 (hconstParts 1)
      have heq := connected_ends r (fun q hq => by
        rw [(hr q).1, (hr q).2, hmarked q hq]) v
      exact (hr v).1.symm.trans (heq.trans (hr v).2)
    · have hw1 : OnParts g x 1 w := by simpa [hb] using hw
      obtain ⟨r, hr⟩ := incidence_labels (hconstParts 0) hw1
      have heq := connected_ends r (fun q hq => by
        rw [(hr q).1, (hr q).2, hmarked q hq]) v
      exact (hr v).2.symm.trans (heq.symm.trans (hr v).1)
  have hactiveV : Active v := ⟨d, hdv, rfl, hdp⟩
  simpa [w, hactiveV] using hwv

/-- A realization is constant on equal first colors at each unmarked vertex. -/
theorem RealizesMarks.local_y {x y : E → ZMod 2} {z : V → ZMod 2}
    (hr : RealizesMarks g x y z)
    (hx : ∀ v b, ((Paired.star g v).filter fun e => x e = b).card = 2) :
    ∀ v, z v = 0 → ∀ e ∈ Paired.star g v, ∀ f ∈ Paired.star g v,
      x e = x f → y e = y f := by
  intro v hz e hev f hfv hxf
  by_cases hef : e = f
  · exact congrArg y hef
  let T := (Paired.star g v).filter fun d => x d = x e
  have heT : e ∈ T := mem_filter.mpr ⟨hev, rfl⟩
  have hfT : f ∈ T := mem_filter.mpr ⟨hfv, hxf.symm⟩
  have hpair : T = {e, f} := by
    apply eq_of_subset_of_card_le
    · intro d hd
      by_contra hdPair
      have hdne : d ≠ e ∧ d ≠ f := by simpa using hdPair
      have hsub : {e, f} ⊆ T.erase d := by
        intro q hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_erase.mpr ⟨hdne.1.symm, heT⟩
        · exact mem_erase.mpr ⟨hdne.2.symm, hfT⟩
      have hcard := card_le_card hsub
      rw [card_pair hef, card_erase_of_mem hd,
        show T.card = 2 by simpa [T] using hx v (x e)] at hcard
      omega
    · rw [show T.card = 2 by simpa [T] using hx v (x e), card_pair hef]
  have hsum := hr.star (x e) v
  rw [hz] at hsum
  have hsumT : (∑ d ∈ T, y d) = 0 := by
    change (∑ d ∈ (Paired.star g v).filter (fun d => x d = x e), y d) = 0
    rw [sum_filter]
    exact hsum
  rw [hpair, sum_pair hef] at hsumT
  exact (show ∀ r s : ZMod 2, r + s = 0 → r = s by decide) _ _ hsumT

/-- Propagation applies to each row of the binary triple. -/
theorem RealizesMarks.reach_rows {x y : E → ZMod 2} {z u : V → ZMod 2}
    (hr : RealizesMarks g x y z)
    (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hx : ∀ v b, ((Paired.star g v).filter fun e => x e = b).card = 2)
    (hc : Connected (incidence g x) (univ.filter fun v => z v = 1))
    (i : Fin 3) {a c : ZMod 2} (hu : OnParts g (triple x y i) a u)
    (hmark : ∀ v, z v = 1 → u v = c) :
    ∀ v, (∃ e ∈ Paired.star g v, triple x y i e = a) → u v = c := by
  apply rainbow_reach hloop hc
  · intro v hz e hev f hfv hxf
    fin_cases i
    · exact hxf
    · exact hr.local_y hx v hz e hev f hfv hxf
    · change x e + y e = x f + y f
      rw [hxf, hr.local_y hx v hz e hev f hfv hxf]
  · exact hu
  · exact hmark

#print axioms rainbow_reach
#print axioms RealizesMarks.local_y
#print axioms RealizesMarks.reach_rows

end

end RailBridge.Binary
