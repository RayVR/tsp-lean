import LinkCut

/-!
# The internal graphs of the two sides

Each side has two initial ports. The other two ports come from the edges across the cut.
-/

namespace RailBridge.TwoPort

abbrev Side {V : Type} (z : V → Bool) (b : Bool) := {v // z v = b}
abbrev Inside {V E : Type} (g : E → V × V) (z : V → Bool) (b : Bool) :=
  {e // z (g e).1 = b ∧ z (g e).2 = b}
abbrev Links {V E : Type} (g : E → V × V) (z : V → Bool) :=
  {e // z (g e).1 ≠ z (g e).2}

variable {V E : Type} {g : E → V × V} {a : Port → V} {z : V → Bool}

def induced (g : E → V × V) (z : V → Bool) (b : Bool) (e : Inside g z b) :
    Side z b × Side z b :=
  (⟨(g e).1,e.property.1⟩, ⟨(g e).2,e.property.2⟩)

def linkEnd (e : Links g z) (t : Bool) : Side z t :=
  if he : z (g e).1 = t then ⟨(g e).1,he⟩ else
    ⟨(g e).2, by have hx := e.property; cases t <;> simp_all⟩

def childPort (d : Bool ≃ Links g z)
    (p : ∀ t, Bool ≃ Side (z ∘ a) t) (t : Bool) : Port → Side z t
  | (false,i) => ⟨a (p t i), (p t i).property⟩
  | (true,i) => linkEnd (d i) t

end RailBridge.TwoPort

/-!
# Vertices and ports of the two sides

A cut divides the vertices into two sides.
The two side maps for the ports give a permutation of `Port`.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V E : Type} {g : E → V × V} {a : Port → V} {z : V → Bool}

theorem vertex_order (z : V → Bool) :
    ∃ u : Side z false ⊕ Side z true ≃ V, (∀ i, u (.inl i) = i.val) ∧ (∀ i, u (.inr i) = i.val) :=
  ⟨(Equiv.sumCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl _)).trans <|
    (Equiv.sumComm _ _).trans (Equiv.sumCompl fun v => z v = true), fun _ => rfl, fun _ => rfl⟩

theorem port_order (d : Bool ≃ Links g z)
    (p : ∀ t, Bool ≃ Side (z ∘ a) t)
    (u : Side z false ⊕ Side z true ≃ V)
    (ul : ∀ i, u (.inl i) = i.val) (ur : ∀ i, u (.inr i) = i.val) :
    ∃ π : Equiv.Perm Port, ∀ j,
      u (rim (childPort d p false) (childPort d p true) j) = a (π j) := by
  refine ⟨(Equiv.sigmaEquivProd Bool Bool).symm.trans <|
    (Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv (z ∘ a)), ?_⟩
  rintro ⟨b, i⟩
  cases b
  · exact ul ⟨a (p false i), (p false i).property⟩
  · exact ur ⟨a (p true i), (p true i).property⟩

#print axioms vertex_order
#print axioms port_order

end RailBridge.TwoPort

/-!
# Cardinality of the two sides

A nonconstant cut makes the number of vertices on each side smaller than the full number of vertices.
The cut size equals the number of edges in `Links g z`.
If 2 ports have value `true`, each port side has 2 elements.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V E : Type} {g : E → V × V} {a : Port → V} {z : V → Bool}

theorem smaller_side [Fintype V] (hz : PathSubtour.Nonconstant z) (b : Bool) :
    Fintype.card (Side z b) < Fintype.card V := by
  refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
  intro hsurj
  obtain ⟨u, v, huv⟩ := hz
  have hall : ∀ w, z w = b := fun w => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := hsurj w
    exact hx
  exact huv ((hall u).trans (hall v).symm)

theorem enumerate_edges [Fintype E] {D : Type} [Fintype D] (hd : boundary g z = Fintype.card D) :
    Nonempty (D ≃ Links g z) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_subtype, ← hd, boundary]
  have h : (∑ e : E, jump (z (g e).1) (z (g e).2)) =
      ∑ e : E, if z (g e).1 ≠ z (g e).2 then (1 : ℕ) else 0 :=
    sum_congr rfl fun e _ => by simp [jump, ite_not]
  rw [h, sum_boole, Nat.cast_id]

theorem enumerate_ports (hp : (∑ p, (z (a p)).toNat) = 2) :
    Nonempty (∀ t, Bool ≃ Side (z ∘ a) t) := by
  have htrue : Fintype.card (Side (z ∘ a) true) = 2 := by
    rw [Fintype.card_subtype, ← hp]
    have h : (∑ p : Port, if (z ∘ a) p = true then (1 : ℕ) else 0) =
        ∑ p : Port, (z (a p)).toNat :=
      sum_congr rfl fun p _ => by dsimp; cases z (a p) <;> rfl
    rw [← h, sum_boole, Nat.cast_id]
  refine ⟨fun t => Fintype.equivOfCardEq ?_⟩
  cases t
  · have hfalse : Fintype.card (Side (z ∘ a) false) =
        Fintype.card {p : Port // ¬ (z ∘ a) p = true} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Bool.eq_false_iff)
    rw [Fintype.card_bool, hfalse, Fintype.card_subtype_compl, htrue]
    rfl
  · rw [Fintype.card_bool, htrue]

#print axioms smaller_side
#print axioms enumerate_edges
#print axioms enumerate_ports

end RailBridge.TwoPort
