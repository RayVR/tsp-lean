import SwitchCost

/-!
# Four single rails at each site

The cut condition tests two-color cuts with even counts at each site.
It requires three or more mixed sites for each such cut.
-/

namespace CircuitSwitch

open Finset SquareAxes
open scoped Classical

variable {I E : Type} [Fintype I]

/-- A two-color cut on the rails in the range of `r`. -/
def ActiveCut (r : I → Fin 4 → E) (g : E → Bool) : Prop :=
  ∃ i j k l, g (r i k) ≠ g (r j l)

/-- Test only cuts with an even number of ports of each color at each site. -/
def Protected (r : I → Fin 4 → E) : Prop :=
  ∀ g, ActiveCut r g → (∀ i, Even (ones (g ∘ r i))) →
    3 ≤ (univ.filter fun i => ¬Flat (g ∘ r i)).card

/-- The graph stays connected after the deletion of one or two sites. -/
def ThreeConnected [DecidableEq I] (r : I → Fin 4 → E) : Prop :=
  ∀ A B : Finset I, A.Nonempty → B.Nonempty → Disjoint A B →
    (∀ i ∈ A, ∀ j ∈ B, ∀ k l, r i k ≠ r j l) → 3 ≤ (A ∪ B)ᶜ.card

end CircuitSwitch

/-!
## One circuit on the active rails

For the cut argument each inactive rail gets the color of one fixed active rail.
The prices and the pairs stay the same.
-/

namespace CircuitSwitch

open Finset
open scoped Classical

variable {I E : Type} [Fintype I] {r : I → Fin 4 → E}

/-- No cut with two colors on the active rails respects all the pairs. -/
def Single (r : I → Fin 4 → E) (b : I → Bool) : Prop :=
  ∀ g, (∀ i, Pairs (b i) (g ∘ r i)) → ∀ i j k l, g (r i k) = g (r j l)

theorem Protected.connect [Nonempty I] [Fintype E]
    (h : Protected r) (he : ∀ g : E → Bool, Even (∑ i, ones (g ∘ r i)))
    (p : I → Bool → ℝ) :
    ∃ d, Single r d ∧ (∑ i, p i (d i)) ≤ ∑ i, charge (p i false) (p i true) := by
  obtain ⟨a⟩ := ‹Nonempty I›
  let anchor := r a 0
  letI : Nonempty E := ⟨anchor⟩
  let keep := fun u : E => if ∃ i k, u = r i k then u else anchor
  let link := fun u => (u,keep u)
  have ha (i k) : keep (r i k) = r i k := if_pos ⟨i,k,rfl⟩
  have hc : ThreeSites r link := by
    intro f hf hn hp
    apply h f _ hp
    by_contra! hno
    unfold ActiveCut at hno
    push_neg at hno
    have hall (u) : f u = f anchor := by
      change f (link u).1 = _
      rw [hf u]
      change f (keep u) = _
      unfold keep
      split
      · next hu =>
          obtain ⟨i,k,rfl⟩ := hu
          exact hno i a k 0
      · rfl
    obtain ⟨u,v,hn⟩ := hn
    exact hn ((hall u).trans (hall v).symm)
  obtain ⟨d,hd,hp⟩ := circuit_cost (r := r) (e := link) (fun g _ => he g) hc p
  refine ⟨d,?_,hp⟩
  intro g hg i j k l
  have hfix : Fixed link (g ∘ keep) := by
    intro u
    change g (keep u) = g (keep (keep u))
    have hi : ∃ i k, keep u = r i k := by
      unfold keep
      split
      · assumption
      · exact ⟨a,0,rfl⟩
    obtain ⟨m,k',hm⟩ := hi
    rw [hm,ha]
  have hg' : Honors r link d (g ∘ keep) := by
    refine ⟨hfix,fun m => ?_⟩
    have eq : (g ∘ keep) ∘ r m = g ∘ r m := funext fun z => congrArg g (ha m z)
    rw [eq]
    exact hg m
  simpa [ha] using hd _ hg' (r i k) (r j l)

#print axioms Protected.connect

end CircuitSwitch
