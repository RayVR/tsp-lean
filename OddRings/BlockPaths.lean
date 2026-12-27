import OddRings.Frame

/-!
# Paths through an odd block

For a specified single pin, one path covers all nine cities.
The other seven edges form two paths and cover all nine cities again.
The single pin always goes to the first pin at the back.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank

def mark (m i : Fin 3) : Bool := decide (i ≠ m)

def mate (m : Fin 3) := Equiv.swap m 0

/-- Each row lists the edges of the two shorter paths. -/
def short (m : Fin 3) (e : Fin 15) : Bool :=
  decide (e ∈ (![{0,1,4,8,9,11,14}, {1,3,4,7,10,11,14},
    {1,5,6,8,9,11,12}] m : Finset (Fin 15)))

theorem block_degree (m : Fin 3) (b : Bool) (f : Site → ℕ) :
    (∑ e ∈ color (short m) b, (f (pole e).1 + f (pole e).2)) +
      (∑ j ∈ color (mark m) b, (f (front j) + f (back (mate m j)))) = 2 * ∑ w, f w := by
  have h : ∀ (m : Fin 3) (b : Bool) (u : Site),
      (∑ e ∈ color (short m) b, ((if (pole e).1 = u then 1 else 0) +
        (if (pole e).2 = u then 1 else 0))) +
      (∑ j ∈ color (mark m) b, ((if front j = u then 1 else 0) +
        (if back (mate m j) = u then 1 else 0))) = 2 := by decide +kernel
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl fun u _ => congrArg (· * f u) (h m b u)
  simp only [add_mul,sum_mul,ite_mul,zero_mul,one_mul,sum_add_distrib] at he
  rw [sum_comm,sum_comm (s := univ) (t := color (short m) b),
    sum_comm (s := univ) (t := color (mark m) b),
    sum_comm (s := univ) (t := color (mark m) b)] at he
  simpa [sum_add_distrib,mul_sum] using he

private def bits (a b c d e f h i j : Bool) : Site → Bool := ![a,b,c,d,e,f,h,i,j]

private theorem boolean (m : Fin 3) (z a b c d e f h i j : Bool) :
    let y := bits a b c d e f h i j
    (∀ e ∈ color (short m) z, y (pole e).1 = y (pole e).2) →
    (∀ i ∈ color (mark m) z, y (front i) = y (back (mate m i))) ∧
      (∀ w, ∃ i ∈ color (mark m) z, y w = y (front i)) := by
  revert m z a b c d e f h i j
  decide +kernel

#print axioms block_degree
#print axioms boolean

theorem block_labels {Y : Type} (m : Fin 3) (b : Bool) (f : Site → Y)
    (he : ∀ e ∈ color (short m) b, f (pole e).1 = f (pole e).2) :
    (∀ i ∈ color (mark m) b, f (front i) = f (back (mate m i))) ∧
      (∀ w, ∃ i ∈ color (mark m) b, f w = f (front i)) := by
  classical
  have h (u : Site) :
      let y (w) := decide (f u = f w)
      (∀ i ∈ color (mark m) b, y (front i) = y (back (mate m i))) ∧
      (∀ w, ∃ i ∈ color (mark m) b, y w = y (front i)) := by
    let y (w) := decide (f u = f w)
    have h' : ∀ e ∈ color (short m) b, y (pole e).1 = y (pole e).2 := by
      intro e he'
      simp [y,he e he']
    have hy : bits (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (y 8) = y := by
      funext i
      fin_cases i <;> rfl
    have hp := boolean m b (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (y 8)
    rw [hy] at hp
    exact hp h'
  constructor
  · intro i hi
    simpa using (h (front i)).1 i hi
  intro w
  obtain ⟨i,hi,h'⟩ := (h w).2 w
  exact ⟨i,hi,by simpa using h'⟩

theorem pick_pin (t : Fin 3 → Bool) (h : PathSubtour.Nonconstant t) :
    ∃ (m : Fin 3) (z : Bool), ∀ i, t i = (mark m i ^^ z) := by
  obtain ⟨π,z,hπ⟩ := pick_order t h
  refine ⟨π 0,z,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := π.surjective i
  simp [hπ,mark,shortPin]

#print axioms block_labels
#print axioms pick_pin

end
end RailBridge.OddRing
