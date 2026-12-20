import LinkSides
import PortJunction

/-!
# The edge order of the two sides

The internal edges of each side and the cut edges give a bijection with all edges.
Each edge has the same endpoints as in the initial graph, in the same or opposite order.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V E : Type} {g : E → V × V} {a : Port → V} {z : V → Bool}

variable {D : Type}

private def edgeFun (d : D ≃ Links g z) :
    Inside g z false ⊕ Inside g z true ⊕ D → E
  | .inl e => e.val
  | .inr (.inl e) => e.val
  | .inr (.inr i) => (d i).val

private def edgeInv (d : D ≃ Links g z) (e : E) :
    Inside g z false ⊕ Inside g z true ⊕ D :=
  if h1 : z (g e).1 = false ∧ z (g e).2 = false then
    .inl ⟨e, h1⟩
  else if h2 : z (g e).1 = true ∧ z (g e).2 = true then
    .inr (.inl ⟨e, h2⟩)
  else
    .inr (.inr (d.symm ⟨e, by cases h3 : z (g e).1 <;> cases h4 : z (g e).2 <;> simp_all⟩))

def edgeEquiv (d : D ≃ Links g z) :
    Inside g z false ⊕ Inside g z true ⊕ D ≃ E where
  toFun := edgeFun d
  invFun := edgeInv d
  left_inv x := by
    rcases x with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | i
    · simp [edgeFun, edgeInv, h1, h2]
    · simp [edgeFun, edgeInv, h1, h2]
    · dsimp [edgeFun, edgeInv]
      have hne := (d i).property
      split_ifs with h1 h2
      · simp_all
      · simp_all
      · simp
  right_inv e := by
    dsimp [edgeFun, edgeInv]
    split_ifs <;> simp [edgeFun]

/-- The endpoint of a cut edge on a given side. -/
def outerEnds (d : Port ≃ Links g z) (t : Bool) (i : Port) : Side z t := linkEnd (d i) t

private theorem cut_edge_order {x : V × V} (e : Links g z) (hx : x = g e.val) :
    x = ((linkEnd e false).val, (linkEnd e true).val) ∨
    x = ((linkEnd e true).val, (linkEnd e false).val) := by
  rcases Bool.eq_false_or_eq_true (z (g e.val).1) with h | h <;> simp [hx, linkEnd, h]

theorem junction_order (d : Port ≃ Links g z)
    (u : Side z false ⊕ Side z true ≃ V)
    (ul : ∀ i, u (.inl i) = i.val) (ur : ∀ i, u (.inr i) = i.val) :
    Carries (junction (induced g z false) (outerEnds d false)
      (induced g z true) (outerEnds d true)) g u (edgeEquiv d) := by
  rintro (e | e | i)
  · left
    simp [edgeEquiv, edgeFun, junction, induced, ul]
  · left
    simp [edgeEquiv, edgeFun, junction, induced, ur]
  · simp only [junction, ul, ur, outerEnds]
    exact cut_edge_order (d i) rfl

theorem interior_price [Fintype E] [Fintype D] (d : D ≃ Links g z) (w : E → ℝ) :
    (∑ e, w (edgeEquiv d (.inl e))) + (∑ e, w (edgeEquiv d (.inr (.inl e)))) +
      (∑ e, if z (g e).1 ≠ z (g e).2 then w e else 0) = ∑ e, w e := by
  rw [← Equiv.sum_comp (edgeEquiv d) w,
      ← Equiv.sum_comp (edgeEquiv d) (fun e => if z (g e).1 ≠ z (g e).2 then w e else 0)]
  simp only [Fintype.sum_sum_type, edgeEquiv, Equiv.coe_fn_mk, edgeFun]
  have same (t : Bool) (e : Inside g z t) : z (g e).1 = z (g e).2 :=
    e.property.1.trans e.property.2.symm
  have diff (i : D) : z (g (d i)).1 ≠ z (g (d i)).2 := (d i).property
  simp [same, diff, add_assoc]

theorem edge_order (d : Bool ≃ Links g z)
    (p : ∀ t, Bool ≃ Side (z ∘ a) t)
    (u : Side z false ⊕ Side z true ≃ V)
    (ul : ∀ i, u (.inl i) = i.val) (ur : ∀ i, u (.inr i) = i.val) :
    ∃ v : Inside g z false ⊕ Inside g z true ⊕ Bool ≃ E,
      Carries (link (induced g z false) (childPort d p false)
        (induced g z true) (childPort d p true)) g u v := by
  refine ⟨edgeEquiv d, ?_⟩
  rintro (e | e | i)
  · left
    simp [edgeEquiv, edgeFun, link, induced, ul]
  · left
    simp [edgeEquiv, edgeFun, link, induced, ur]
  · simp only [link, ul, ur, childPort]
    exact cut_edge_order (d i) rfl

#print axioms edge_order
#print axioms junction_order
#print axioms interior_price

end RailBridge.TwoPort
