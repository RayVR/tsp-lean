import CubicShores.Side

/-!
# Closure of a shore

Keep the stars on one side. Each nonempty set of contacts of the
same end type gets one extra star. At a cut of size four the two
extra stars share a new edge.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {B : Finset E} {e : E}

/-- Join all remaining ends of one type at one vertex. -/
def cap (B : Finset E) (p : E → Finset E) (X : Finset E) (e : E) :=
  if e ∈ X then p e else B \ X

theorem original (B : Finset E) (p : E → Finset E) (he : e ∈ X) :
    cap B p X e = p e := if_pos he

theorem extra (B : Finset E) (p : E → Finset E) (he : e ∉ X) :
    cap B p X e = B \ X := if_neg he

theorem Side.close (hx : Side A p X) (hp : Stars A p 3) (hs : X ⊆ B)
    (hc : X = B ∨ (B \ X).card = 3) : Stars B (CubicShores.cap B p X) 3 := by
  constructor
  · intro a ha
    by_cases h : a ∈ X
    · exact (original B p h).symm ▸ hp.self (hx.sub h)
    rw [extra B p h]
    exact mem_sdiff.mpr ⟨ha,h⟩
  · intro a _
    by_cases h : a ∈ X
    · rw [original B p h]
      exact (hx.closed h).trans hs
    rw [extra B p h]
    exact sdiff_subset
  · intro a _ f hf
    by_cases h : a ∈ X
    · rw [original B p h] at hf ⊢
      rw [original B p (hx.closed h hf), hp.eq (hx.sub h) hf]
    rw [extra B p h] at hf ⊢
    exact extra B p (mem_sdiff.mp hf).2
  · intro a ha
    by_cases h : a ∈ X
    · rw [original B p h]
      exact hp.size (hx.sub h)
    rw [extra B p h]
    exact hc.resolve_left (fun heq => h (heq.symm ▸ ha))

theorem Side.inside (hu : Side B (cap B p X) U) :
    U ⊆ X ∨ B \ X ⊆ U := by
  by_cases h : U ⊆ X
  · exact Or.inl h
  obtain ⟨e,he⟩ := sdiff_nonempty.mpr h
  have hs := hu.closed (mem_sdiff.mp he).1
  rw [extra B p (mem_sdiff.mp he).2] at hs
  exact Or.inr hs

theorem Side.lift (hx : Side A p X) (hu : Side B (cap B p X) U) (hs : U ⊆ X) :
    Side A p U :=
  ⟨hs.trans hx.sub,fun _ h => by rw [← original B p (hs h)]; exact hu.closed h⟩

theorem Side.lower (hu : Side A p U) (hs : U ⊆ X) (hx : X ⊆ B) :
    Side B (cap B p X) U :=
  ⟨hs.trans hx,fun _ h => by rw [original B p (hs h)]; exact hu.closed h⟩

theorem Side.part (hx : Side A p X) (hu : Side B (cap B p X) U) : Side A p (X ∩ U) := by
  refine ⟨inter_subset_left.trans hx.sub,?_⟩
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
  have hi := hu.closed h₂
  rw [original B p h₁] at hi
  exact subset_inter (hx.closed h₁) hi

structure Frame (A : Finset E) (p q : E → Finset E) (X Y B : Finset E) : Prop where
  sub : B ⊆ A
  x : Side A p X
  y : Side A q Y
  xs : X ⊆ B
  ys : Y ⊆ B
  cx : X = B ∨ (B \ X).card = 3
  cy : Y = B ∨ (B \ Y).card = 3
  joint : X ≠ B → Y ≠ B →
    (B \ (X ∪ Y)).Nonempty ∧ Brace A p q ∧ 6 < X.card + Y.card
  room : 3 < (A \ X).card + (A \ Y).card

theorem Frame.symm (hf : Frame A p q X Y B) : Frame A q p Y X B where
  sub := hf.sub
  x := hf.y
  y := hf.x
  xs := hf.ys
  ys := hf.xs
  cx := hf.cy
  cy := hf.cx
  joint hy hx := by
    obtain ⟨h₁,h₂,h₃⟩ := hf.joint hx hy
    rw [union_comm, add_comm]
    refine ⟨h₁,?_,h₃⟩
    intro u v hs
    rcases hs with ⟨hu,hv,hw,ha,hb⟩
    exact h₂ v u ⟨hv,hu,(width_comm _ _).trans hw,by omega,by omega⟩
  room := by rw [add_comm]; exact hf.room

theorem Frame.below (hf : Frame A p q X Y B) (h : Cubic A p q)
    (hu : Side B (cap B p X) U) (hw : Side B (cap B q Y) W)
    (hp : Proper B U W) (hu' : U ⊆ X) (hw' : W ⊆ Y) : 3 ≤ width U W := by
  apply h.cut (hf.x.lift hu hu') (hf.y.lift hw hw')
  refine ⟨hp.1,or_iff_not_imp_left.mpr ?_⟩
  intro hn hwa
  have he := not_not.mp hn
  have huB : U = B := Subset.antisymm hu.sub (he.symm ▸ hf.sub : B ⊆ U)
  have hwB : W = B := Subset.antisymm hw.sub (hwa.symm ▸ hf.sub : B ⊆ W)
  exact hp.2.elim (fun x => x huB) (fun x => x hwB)

end CubicShores
