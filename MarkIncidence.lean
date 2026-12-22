import MarkedTransfers
import GraphBoundary

/-!
# The graph of the components of the two colors

Use one node for each component of each color.
Each initial vertex gives an edge between its two nodes.
A balanced set of vertices is an even edge set of this graph.
-/

namespace RailBridge.Binary
open Finset
noncomputable section

variable {V E : Type} {g : E → V × V} {x : E → ZMod 2}

private def samePart (g : E → V × V) (x : E → ZMod 2) (a : ZMod 2) : Setoid V where
  r i j := ∀ u, OnParts g x a u → u i = u j
  iseqv := ⟨fun _ _ _ => rfl, fun h u hu => (h u hu).symm,
    fun h₁ h₂ u hu => (h₁ u hu).trans (h₂ u hu)⟩

abbrev CycleNode (g : E → V × V) (x : E → ZMod 2) :=
  Quotient (samePart g x 0) ⊕ Quotient (samePart g x 1)

def incidence (g : E → V × V) (x : E → ZMod 2) (v : V) :
    CycleNode g x × CycleNode g x :=
  (.inl (Quotient.mk _ v), .inr (Quotient.mk _ v))

theorem incidence_parts {W : Type} (f : CycleNode g x → W) (e : E) :
    (x e = 0 → f (incidence g x (g e).1).1 = f (incidence g x (g e).2).1) ∧
    (x e = 1 → f (incidence g x (g e).1).2 = f (incidence g x (g e).2).2) := by
  constructor
  · intro he
    exact congrArg (fun t => f (.inl t)) (Quotient.sound
      (show (samePart g x 0).r (g e).1 (g e).2 from
        fun u hu => sub_eq_zero.mp (hu e he)))
  · intro he
    exact congrArg (fun t => f (.inr t)) (Quotient.sound
      (show (samePart g x 1).r (g e).1 (g e).2 from
        fun u hu => sub_eq_zero.mp (hu e he)))

theorem incidence_cover (r : CycleNode g x) :
    ∃ v, r = (incidence g x v).1 ∨ r = (incidence g x v).2 := by
  rcases r with r | r
  · obtain ⟨v,rfl⟩ := Quotient.exists_rep r
    exact ⟨v, Or.inl rfl⟩
  · obtain ⟨v,rfl⟩ := Quotient.exists_rep r
    exact ⟨v, Or.inr rfl⟩

theorem incidence_labels {u w : V → ZMod 2} (hu : OnParts g x 0 u)
    (hw : OnParts g x 1 w) :
    ∃ f : CycleNode g x → ZMod 2, ∀ v,
      f (incidence g x v).1 = u v ∧ f (incidence g x v).2 = w v :=
  ⟨Sum.elim (Quotient.lift u (fun _ _ h => h u hu))
    (Quotient.lift w (fun _ _ h => h w hw)), fun _ => ⟨rfl,rfl⟩⟩

variable [Fintype V] {z : V → ZMod 2}

theorem incidence_flow_iff : Flow (incidence g x) z ↔ BalancedMarks g x z := by
  constructor
  · intro hz a u hu
    have h0 : ∀ b, OnParts g x b (fun _ => 0) := by
      intro b e _
      simp [diff]
    fin_cases a
    · obtain ⟨f,hf⟩ := incidence_labels hu (h0 1)
      simpa [diff, fun v => (hf v).1, fun v => (hf v).2] using hz f
    · obtain ⟨f,hf⟩ := incidence_labels (h0 0) hu
      simpa [diff, CharTwo.sub_eq_add, fun v => (hf v).1, fun v => (hf v).2] using hz f
  · intro hz f
    have hl := hz 0 (fun v => f (incidence g x v).1) (fun e he =>
      sub_eq_zero.mpr ((incidence_parts f e).1 he))
    have hr := hz 1 (fun v => f (incidence g x v).2) (fun e he =>
      sub_eq_zero.mpr ((incidence_parts f e).2 he))
    simp only [diff, mul_sub, sum_sub_distrib, hl, hr, sub_self]

#print axioms incidence_flow_iff

end
end RailBridge.Binary
