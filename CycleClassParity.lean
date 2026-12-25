import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# The local parity identity for eight cycle classes

The three edge values at a vertex span a plane in the binary space of dimension three.
The parity of the nonzero dual values gives the obstruction to translation at this vertex.
-/

namespace RailBridge.CycleClasses

open Module

abbrev Word := Fin 3 → ZMod 2

theorem cancel {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v,show (2 : ZMod 2) = 0 by decide,zero_smul]

theorem equal_of_zero {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {v w : V}
    (h : v + w = 0) : v = w :=
  add_right_cancel (h.trans (cancel w).symm)

private theorem independent {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {x y : V}
    (hx : x ≠ 0) (hy : y ≠ 0) (hp : x + y ≠ 0) :
    LinearIndependent (ZMod 2) ![x,y] := by
  apply LinearIndependent.pair_iff.mpr
  have bit : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  intro i j
  rcases bit i with rfl|rfl <;> rcases bit j with rfl|rfl <;> simp [hx,hy,hp]

/-- Two different nonzero forms cannot vanish on the same plane. -/
private theorem plane {x y : Word} {a b : Dual (ZMod 2) Word}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (hax : a x = 0) (hay : a y = 0) (hbx : b x = 0) (hby : b y = 0) : False := by
  let W : Subspace (ZMod 2) Word := Submodule.span (ZMod 2) (Set.range ![x,y])
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hd : finrank (ZMod 2) W = 2 := finrank_span_eq_card (independent hx hy hxy)
  have h3 : finrank (ZMod 2) Word = 3 := Module.finrank_fin_fun _
  have hmem (f : Dual (ZMod 2) Word) (h1 : f x = 0) (h2 : f y = 0) :
      f ∈ W.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    have hk : W ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker]
      fin_cases j <;> assumption
    exact fun z hz => hk hz
  let A : W.dualAnnihilator := ⟨a,hmem a hax hay⟩
  let B : W.dualAnnihilator := ⟨b,hmem b hbx hby⟩
  have hi : LinearIndependent (ZMod 2) ![A,B] :=
    independent (fun h => ha (congrArg Subtype.val h)) (fun h => hb (congrArg Subtype.val h))
      (fun h => hab (congrArg Subtype.val h))
  have hle := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

open Classical in
noncomputable def live (a : Dual (ZMod 2) Word) : ZMod 2 := if a = 0 then 0 else 1

/-- Sum the three local terms around a triangle. The value counts the nonzero
forms modulo two. This is the local step of the cycle double cover proof. -/
theorem local_parity {x y z : Word} {a b c : Dual (ZMod 2) Word}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hs : x + y + z = 0)
    (hd : a + b + c = 0) (ha : a x = 0) (hb : b y = 0) (hc : c z = 0) :
    a y + b z + c x = live a + live b + live c := by
  have hxy := equal_of_zero hs
  have hab := equal_of_zero hd
  subst z c
  simp only [LinearMap.add_apply,map_add,ha,hb,zero_add,add_zero] at hc ⊢
  have he := (equal_of_zero hc).symm
  rw [add_assoc,cancel (b x),add_zero]
  by_cases h : a = 0
  · subst a
    rw [zero_add]
    simp only [live,LinearMap.zero_apply,if_true,zero_add,cancel]
  by_cases h' : b = 0
  · subst b
    rw [he]
    simp [live,h,cancel]
  by_cases h'' : a + b = 0
  · have hh := equal_of_zero h''
    rw [hh,hb]
    simp [live,h',cancel]
  have hn : a y ≠ 0 := fun h0 => plane hx hy hz h h' h'' ha h0 (he.symm.trans h0) hb
  have ho : a y = 1 := (show ∀ v : ZMod 2, v ≠ 0 → v = 1 by decide) _ hn
  simp [live,h,h',h'',ho,cancel]

#print axioms local_parity

end RailBridge.CycleClasses
