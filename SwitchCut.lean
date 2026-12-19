import ThirdConnection
import SquareStates

/-!
# A change of pairs at a four-port site

A cut that keeps each pair together can split a site into two colors.
If it does, the other choice joins the two parts at that site.
The proof uses parity for the intersection of two cuts.
-/

namespace CircuitSwitch

open Finset SquareAxes

/-- The two possible local connections in cyclic order. -/
def Pairs (b : Bool) (x : Fin 4 → Bool) : Prop :=
  if b then x 0 = x 1 ∧ x 2 = x 3 else x 0 = x 3 ∧ x 1 = x 2

def Flat (x : Fin 4 → Bool) : Prop :=
  x 0 = x 1 ∧ x 0 = x 2 ∧ x 0 = x 3

def ones (x : Fin 4 → Bool) : ℕ := ∑ k, bit (x k)

theorem Pairs.even {b : Bool} {x : Fin 4 → Bool} (h : Pairs b x) :
    Even (ones x) := by
  rw [ones,Fin.sum_univ_four]
  cases b <;> simp [Pairs] at h <;> obtain ⟨h₁,h₂⟩ := h
  · exact ⟨bit (x 3) + bit (x 2),by rw [h₁,h₂]; omega⟩
  · exact ⟨bit (x 1) + bit (x 3),by rw [h₁,h₂]; omega⟩

theorem Flat.pairs {x : Fin 4 → Bool} (h : Flat x) (b : Bool) : Pairs b x := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp [Pairs,← h₁,← h₂,← h₃]

theorem Pairs.meet {b : Bool} {x y : Fin 4 → Bool} (hx : Pairs b x) (hy : Pairs b y) :
    Pairs b (fun k => x k && y k) := by
  cases b <;> simp [Pairs] at hx hy ⊢ <;> simp [hx.1,hx.2,hy.1,hy.2]

private theorem meet_at_change {b : Bool} {x y : Fin 4 → Bool}
    (hx : Pairs b x) (hs : ¬Flat x) (hy : Pairs (!b) y)
    (he : Even (ones (fun k => x k && y k))) : Flat y := by
  rw [ones,Fin.sum_univ_four] at he
  cases b <;> simp [Pairs,Flat] at hx hs hy ⊢ <;>
    simp only [hx.1,hx.2,hy.1,hy.2] at he hs ⊢
  · cases h : x 3 <;> cases k : x 2 <;> cases l : y 1 <;> cases m : y 3 <;>
      simp [h,k,l,m,bit] at he hs ⊢
  · cases h : x 1 <;> cases k : x 3 <;> cases l : y 3 <;> cases m : y 2 <;>
      simp [h,k,l,m,bit] at he hs ⊢

variable {I R V : Type} {r : I → Fin 4 → V} {e : R → V × V}

/-- The two ends of each fixed link have the same color. -/
def Fixed (e : R → V × V) (f : V → Bool) : Prop :=
  ∀ k, f (e k).1 = f (e k).2

/-- The cut separates no fixed link or selected pair. -/
def Honors (r : I → Fin 4 → V) (e : R → V × V) (b : I → Bool) (f : V → Bool) : Prop :=
  Fixed e f ∧ ∀ i, Pairs (b i) (f ∘ r i)

variable [Fintype I]

/-- Each color has an even number of ports if the cut misses the fixed links. -/
def Balanced (r : I → Fin 4 → V) (e : R → V × V) : Prop :=
  ∀ f, Fixed e f → Even (∑ i, ones (f ∘ r i))

theorem Balanced.change {b : I → Bool} {i : I} {f g : V → Bool} [DecidableEq I]
    (h : Balanced r e) (hg : Honors r e b g) (hs : ¬Flat (g ∘ r i))
    (hf : Honors r e (Function.update b i (!b i)) f) :
    Honors r e b f ∧ Flat (f ∘ r i) := by
  let a := fun v => g v && f v
  have he := h a (fun k => by simp [a,hg.1 k,hf.1 k])
  have hrest : Even (∑ j ∈ univ.erase i, ones (a ∘ r j)) := by
    apply even_sum
    intro j hj
    have hp := hf.2 j
    rw [Function.update_of_ne (mem_erase.mp hj).1] at hp
    exact ((hg.2 j).meet hp).even
  rw [← add_sum_erase _ _ (mem_univ i)] at he
  have hi := hf.2 i
  rw [Function.update_self] at hi
  have hx := meet_at_change (hg.2 i) hs hi (by
    change Even (ones (a ∘ r i))
    rw [Nat.even_add] at he
    exact he.mpr hrest)
  refine ⟨⟨hf.1,fun j => ?_⟩,hx⟩
  by_cases hji : j = i
  · subst j
    exact hx.pairs _
  simpa [hji] using hf.2 j

#print axioms Balanced.change

end CircuitSwitch
