import PriceSplice

/-!
# A cycle with edges of steps one and two

The index of a chord is its middle vertex.
The first two ports point forward. The other two point back.
-/

namespace RailBridge.Paired.CycleBand
open Finset
variable {m : ℕ}

abbrev City (m : ℕ) := Fin (m+1)
abbrev Edge (m : ℕ) := City m × Bool

def back (i : City m) : City m :=
  ⟨if i.val = 0 then m else i.val-1, by split <;> omega⟩

def front (i : City m) : City m :=
  ⟨if i.val = m then 0 else i.val+1, by split <;> omega⟩

@[simp] theorem back_front (i : City m) : back (front i) = i := by
  apply Fin.ext
  by_cases h : i.val = m <;> simp [back,front,h]

@[simp] theorem front_back (i : City m) : front (back i) = i := by
  apply Fin.ext
  simp only [back, front]
  split_ifs <;> omega

def graph (e : Edge m) : City m × City m :=
  (if e.2 then back e.1 else e.1, front e.1)

def ports (i : City m) : Fin 4 → Edge m :=
  ![(i,false), (front i,true), (back i,false), (back i,true)]

private theorem distinct (hm : 7 ≤ m) (i : City m) :
    i ≠ back i ∧ back i ≠ front i ∧ i ≠ front i := by
  simp only [Ne, Fin.ext_iff, back, front]
  split_ifs <;> omega

theorem ports_inj (hm : 7 ≤ m) (i : City m) : Function.Injective (ports i) := by
  obtain ⟨ha,hb,_⟩ := distinct hm i
  intro a b
  fin_cases a <;> fin_cases b <;> simp [ports,ha,ha.symm,hb,hb.symm]

theorem ports_star (hm : 7 ≤ m) (i : City m) :
    univ.image (ports i) = star graph i := by
  ext ⟨j,b⟩
  have h₁ : front j = i ↔ j = back i :=
    ⟨fun h => by rw [← h,back_front],fun h => by rw [h,front_back]⟩
  have h₂ : back j = i ↔ j = front i :=
    ⟨fun h => by rw [← h,front_back],fun h => by rw [h,back_front]⟩
  have hd : (graph (j,b)).1 ≠ (graph (j,b)).2 := by
    cases b
    · exact (distinct hm j).2.2
    · exact (distinct hm j).2.1
  have hor : (decide ((graph (j,b)).1 = i) ≠ decide ((graph (j,b)).2 = i)) ↔
      (graph (j,b)).1 = i ∨ (graph (j,b)).2 = i := by
    by_cases ha : (graph (j,b)).1 = i
    · simp [ha,show (graph (j,b)).2 ≠ i from fun h => hd (ha.trans h.symm)]
    · simp [ha]
  simp only [star, mem_filter, mem_univ, true_and, hor, mem_image, Fin.exists_fin_succ]
  cases b <;> simp [ports,graph,h₁,h₂,eq_comm (a := j)]

def paint (t : ℕ → Bool) (e : Edge m) : Bool :=
  if e.2 then t e.1.val else t e.1.val ^^ t (front e.1).val

def bits (a b c : Bool) : Fin 4 → Bool := ![b ^^ c,c,a ^^ b,a]

theorem read_bits (t : ℕ → Bool) (i : City m) :
    paint t ∘ ports i = bits (t (back i).val) (t i.val) (t (front i).val) := by
  funext j
  fin_cases j <;> simp [paint,ports,bits]

theorem paint_even (hm : 7 ≤ m) (t : ℕ → Bool) :
    Parity (graph (m := m)) (paint t) := by
  intro i
  rw [← ports_star hm,sum_image (ports_inj hm i).injOn]
  change Even (∑ j, ((paint t ∘ ports i) j).toNat)
  rw [read_bits]
  exact (show ∀ a b c, Even (∑ j, (bits a b c j).toNat) by unfold bits; decide) _ _ _

#print axioms ports_star
#print axioms paint_even

end RailBridge.Paired.CycleBand
