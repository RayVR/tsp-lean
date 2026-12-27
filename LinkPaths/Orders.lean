import LinkPaths.Classes
import SixBlocks.Varied

/-!
# Connectivity of the two colors in each order

A marked edge needs two specified bits in the three orders.
Each order has its own choices on all other edges.
A single partition into connected classes is sufficient.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {D : Finset E} {c : E → Fin 3}

/-- In each order the two bits give connected even sets.
Only marked edges have prescribed bits. -/
def Orders (g : E → V × V) (D : Finset E) (c : E → Fin 3) : Prop :=
  ∃ x : Fin 3 → E → Bool,
    (∀ r b, Connected g (color (x r) b) ∧ EvenState g (color (x r) b)) ∧
    ∀ r e, e ∈ D → c e ≠ r → x r e = decide (c e = r+1)

variable [DecidableEq V]

/-- The same marked classes work for all even requests on the six ports.
The two color classes must each span the interior without repairs. -/
def Response (g : E → V × V) (t : Hub → V) (D : Finset E) (c : E → Fin 3) : Prop :=
  ∀ r : Fin 3, ∀ x : Hub → Bool, (∀ b, Even (color x b).card) →
    ∃ y : E → Bool,
      (∀ b, Connected g (color y b) ∧ ∀ v, incidences g t y x b v % 2 = 0) ∧
      ∀ e ∈ D, c e ≠ r → y e = decide (c e = r+1)

variable {B : Type} [Fintype B] [DecidableEq B] {a : B × Hub ≃ E × Bool}

omit [DecidableEq B] in
theorem orders_of_classes
    (hc : ∀ i, Connected (baseSix a) (univ.filter fun e => c e = i)) :
    Orders (baseSix a) univ c := by
  obtain ⟨x,hx,h⟩ := cyclic_colors hc
  exact ⟨x,hx,fun r e _ => h r e⟩

/-- With no marks, the same two bits can serve in all orders. -/
theorem orders_empty [Nontrivial B]
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    Orders (baseSix a) ∅ c := by
  obtain ⟨x,hx,_⟩ := link_pair hd h6
  exact ⟨fun _ => x,fun _ => hx,by simp⟩

#print axioms orders_of_classes
#print axioms orders_empty

variable {U F : B → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (F i)]
    {d : ∀ i, F i → U i × U i} {t : ∀ i, Hub → U i}
    {K : ∀ i, Finset (F i)} {C : ∀ i, F i → Fin 3}

/-- Each replacement can retain its own marked edges.
All earlier marks keep their classes. -/
theorem Orders.expand (H : Orders (baseSix a) D c)
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h : ∀ i, Response (d i) (t i) (K i) (C i)) :
    Orders (varied a d t) (patch D K) (Sum.elim (fun u : Sigma F => C u.1 u.2) c) := by
  obtain ⟨x,hx,hf⟩ := H
  have he (r i b) : Even (color (atPorts a (x r) i) b).card := by
    rw [port_card hd]
    exact CycleMidpoint.degree_even (hx r b).2 i
  choose y hy hm using fun r i => h i r (atPorts a (x r) i) (he r i)
  refine ⟨fun r => assign (x r) (y r),fun r b => ⟨?_,?_⟩,?_⟩
  · have hp : patch (∅ : Finset E) (fun i => (∅ : Finset (F i))) = ∅ := by
      ext u
      cases u <;> simp [patch]
    have hv := patch_connect (a := a) (d := d) (t := t) (x := x r) (b := b)
      (Z := ∅) (U := fun _ => ∅) (y := y r)
      (by simpa only [union_empty] using (hx r b).1)
      (fun i => by simpa only [union_empty] using (hy r i b).1)
    simpa only [hp,union_empty] using hv
  · intro f
    rw [varied_sum]
    exact sum_eq_zero fun i _ => even_eval (hy r i b).2 (fun v => f ⟨i,v⟩)
  rintro r (⟨i,e⟩|e) hu
  · exact hm r i e (by simpa [patch] using hu)
  exact hf r e (by simpa [patch] using hu)

#print axioms Orders.expand

end
end RailBridge.SixBlock
