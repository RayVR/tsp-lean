import HexagonEdges

/-!
# Parity after insertion of doubled bridges

The two light sides of a doubled bridge use the two ends of each of its slots.
A change of one copy of the heavy edge restores even degree at each end.
-/

namespace Hexagon

open Finset

variable {V E : Type} (w : Wiring V E)

private theorem double_zero (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem toggle_add (a : ℕ) : (toggle a : ZMod 2) = (a : ZMod 2) + 1 := by
  cases a with
  | zero => simp [toggle]
  | succ n =>
    simp only [toggle, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.cast_succ,
      add_assoc, double_zero, add_zero]

theorem incidence_even (d : Slot → ℕ) (q : Option Slot) (r : Slot → Bool)
    (i : Slot) (b : Bool)
    (hb : Even (unitCount (pair d) q r (if b then i else i-1) + baseCount (pair d) q r i +
      (if d i = 1 ∧ b = r i then 1 else 0))) :
    (unitCount (pair d) q r (if b then i else i-1) : ZMod 2) +
      (heavyCount d q r i : ZMod 2) + (lightCount (d i) (r i) b : ZMod 2) = 0 := by
  have hz : ((unitCount (pair d) q r (if b then i else i-1) + baseCount (pair d) q r i +
      (if d i = 1 ∧ b = r i then 1 else 0) : ℕ) : ZMod 2) = 0 := by
    obtain ⟨a, ha⟩ := hb
    rw [ha, Nat.cast_add, double_zero]
  simp only [Nat.cast_add] at hz
  by_cases h : d i = 2
  · have hn : d i ≠ 1 := by omega
    simp only [hn, false_and, ↓reduceIte, Nat.cast_zero, add_zero] at hz
    simpa only [heavyCount, lightCount, h, ↓reduceIte, toggle_add, Nat.cast_one,
      add_assoc, double_zero, add_zero] using hz
  simpa only [heavyCount, lightCount, h, ↓reduceIte] using hz

theorem Wiring.light_sum_ends [Fintype V] [Fintype E] (m : E → ℕ) (r : E → Bool)
    (f : City V → ZMod 2) :
    (∑ e, ∑ b, (lightCount (m e) (r e) b : ZMod 2) *
      (f (w.tip e false b) + f (w.tip e true b))) =
    ∑ v, ∑ i, ∑ b, (lightCount (m (w.edge v i)) (w.view v r i) b : ZMod 2) *
      f (v,i,b) := by
  rw [w.slot_sum]
  apply sum_congr rfl
  intro e _
  have hs (s : Bool) :
      (∑ b, (lightCount (m (w.edge (w.port (e,s)).1 (w.port (e,s)).2))
        (w.view (w.port (e,s)).1 r (w.port (e,s)).2) b : ZMod 2) *
        f ((w.port (e,s)).1,(w.port (e,s)).2,b)) =
      ∑ b, (lightCount (m e) (r e) b : ZMod 2) * f (w.tip e s b) := by
    simp only [tip,view,port_edge,Prod.mk.eta, Fintype.sum_bool]
    cases w.flip (w.port (e,s)) <;> cases r e <;> simp [lightCount,add_comm]
  simp only [Fintype.sum_bool, hs, mul_add]
  ring

/-- Local even degrees imply the parity equation for all vertex weights. -/
theorem Wiring.count_parity [Fintype V] [Fintype E] (N : Label V E → ℕ)
    (m : E → ℕ) (r : E → Bool)
    (hl : ∀ e b, N (.inr (.inr (e,b))) = lightCount (m e) (r e) b)
    (hb : ∀ v i (b : Bool), (N (.inl (v,if b then i else i-1)) : ZMod 2) +
      N (.inr (.inl (v,i))) + (lightCount (m (w.edge v i)) (w.view v r i) b : ZMod 2) = 0)
    (f : City V → ZMod 2) :
    ∑ a, (N a : ZMod 2) * (f (w.link a).1 + f (w.link a).2) = 0 := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,hl,Wiring.link]
  rw [w.light_sum_ends m r f, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro v _
  let u (i : Slot) := N (.inl (v,i))
  let h (i : Slot) := N (.inr (.inl (v,i)))
  let l (i : Slot) := lightCount (m (w.edge v i)) (w.view v r i)
  have shift : (∑ i, (u i : ZMod 2) * f (v,i+1,false)) =
      ∑ i, (u (i-1) : ZMod 2) * f (v,i,false) := by
    simpa using (Equiv.sum_comp (Equiv.addRight (1 : Slot))
      (fun i => (u (i-1) : ZMod 2) * f (v,i,false)))
  change (∑ i, (u i : ZMod 2) * (f (v,i,true) + f (v,i+1,false))) +
    ((∑ i, (h i : ZMod 2) * (f (v,i,false) + f (v,i,true))) +
    ∑ i, ∑ b, (l i b : ZMod 2) * f (v,i,b)) = 0
  simp only [mul_add, sum_add_distrib]
  rw [shift]
  simp only [← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  have he (b : Bool) : (u (if b then i else i-1) : ZMod 2) + h i + l i b = 0 :=
    hb v i b
  have ht := he true
  have hf := he false
  simp only [Bool.false_eq_true, ↓reduceIte] at ht hf
  rw [Fintype.sum_bool]
  linear_combination f (v,i,true) * ht + f (v,i,false) * hf

theorem expanded_parity [Fintype V] [Fintype E] (m : E → ℕ) (q : V → Option Slot)
    (r : E → Bool)
    (hb : ∀ v i b, Even (unitCount (pair (m ∘ w.edge v)) (q v) (w.view v r)
      (if b then i else i-1) + baseCount (pair (m ∘ w.edge v)) (q v) (w.view v r) i +
      (if m (w.edge v i) = 1 ∧ b = w.view v r i then 1 else 0)))
    (f : City V → ZMod 2) :
    ∑ a, (w.count m q r a : ZMod 2) * (f (w.link a).1 + f (w.link a).2) = 0 := by
  exact w.count_parity (w.count m q r) m r (fun _ _ => rfl)
    (fun v i b => incidence_even _ _ _ _ _ (hb v i b)) f

end Hexagon
