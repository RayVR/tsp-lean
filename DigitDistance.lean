import BalancedDigits
import GridDistance

/-!
# The maximum norm as a distance in one cyclic group

A shortest representative of a residue is its signed expansion.
In particular, the projection from a box of side L into a cyclic
group in base 2L+1 preserves all pair distances.
-/

namespace RailBridge.Digits
open Finset
noncomputable section

open RailBridge.Layers

variable {D L : ℕ}

private def digits (L D : ℕ) (x : ZMod ((2*L+1)^D)) :=
  (signed_digits L D x).choose

private theorem digits_spec (L D : ℕ) (x : ZMod ((2*L+1)^D)) :
    project L (digits L D x) = x ∧ ∀ i, (digits L D x i).natAbs ≤ L :=
  (signed_digits L D x).choose_spec

/-- The length of a residue is its largest absolute digit. -/
def length (L D : ℕ) (x : ZMod ((2*L+1)^D)) : ℕ :=
  univ.sup fun i => (digits L D x i).natAbs

/-- The distance between residues depends only on their difference. -/
def distance (L D : ℕ) (x y : ZMod ((2*L+1)^D)) : ℕ := length L D (y - x)

theorem length_le (L D : ℕ) (x : ZMod ((2*L+1)^D)) : length L D x ≤ L :=
  Finset.sup_le fun i _ => (digits_spec L D x).2 i

theorem length_iff (L D : ℕ) (x : ZMod ((2*L+1)^D)) (n : ℕ) :
    length L D x ≤ n ↔ ∃ v : Fin D → ℤ, project L v = x ∧ ∀ i, (v i).natAbs ≤ n := by
  constructor
  · intro h
    exact ⟨digits L D x,(digits_spec L D x).1,fun i =>
      (le_sup (f := fun j => (digits L D x j).natAbs) (mem_univ i)).trans h⟩
  rintro ⟨v,hv,hd⟩
  by_cases h : L ≤ n
  · exact (length_le _ _ _).trans h
  have he : digits L D x = v := cube_injective (digits_spec L D x).2
    (fun i => (hd i).trans (by omega : n ≤ L)) ((digits_spec L D x).1.trans hv.symm)
  unfold length
  rw [he]
  exact Finset.sup_le fun i _ => hd i

theorem distance_symm (L D : ℕ) (x y : ZMod ((2*L+1)^D)) :
    distance L D x y = distance L D y x := by
  suffices ∀ u v, distance L D u v ≤ distance L D v u from
    le_antisymm (this x y) (this y x)
  intro u v
  obtain ⟨z,hz,hu⟩ := (length_iff L D (u-v) _).mp le_rfl
  exact (length_iff L D (v-u) _).mpr
    ⟨-z,by rw [project_neg,hz,neg_sub],fun i => by simpa using hu i⟩

theorem distance_self (L D : ℕ) (x : ZMod ((2*L+1)^D)) :
    distance L D x x = 0 := Nat.eq_zero_of_le_zero ((length_iff L D (x-x) 0).mpr
      ⟨0,by simp [project],by simp⟩)

theorem distance_triangle (L D : ℕ) (x y z : ZMod ((2*L+1)^D)) :
    distance L D x z ≤ distance L D x y + distance L D y z := by
  obtain ⟨v,hv,ha⟩ := (length_iff L D (y-x) _).mp le_rfl
  obtain ⟨w,hw,hb⟩ := (length_iff L D (z-y) _).mp le_rfl
  exact (length_iff L D (z-x) _).mpr
    ⟨v+w,by rw [project_add,hv,hw,add_comm (y-x),sub_add_sub_cancel],
      fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ha i) (hb i))⟩

variable {W A : Type} [Fintype A]

/-- An order of the axes determines the digit positions. -/
def encode (L : ℕ) (e : Fin D ≃ A) (u : W → A → ℕ) (i : W) : ZMod ((2*L+1)^D) :=
  project L (fun a => (u i (e a) : ℤ))

theorem encode_isometry (e : Fin D ≃ A) {u : W → A → ℕ}
    (h : ∀ i a, u i a < L) (i j) :
    distance L D (encode L e u i) (encode L e u j) = boxDist u i j := by
  let v (i : W) (a : Fin D) := (u i (e a) : ℤ)
  have hv (a) : ((v j - v i) a).natAbs = Nat.dist (u i (e a)) (u j (e a)) := by
    simp only [Pi.sub_apply,v,Nat.dist]
    omega
  let x := encode L e u j - encode L e u i
  have he : digits L D x = v j - v i := by
    apply cube_injective (digits_spec L D x).2
    · intro a
      have hi := h i (e a)
      have hj := h j (e a)
      rw [hv]
      unfold Nat.dist
      omega
    rw [(digits_spec L D x).1,project_sub]
    rfl
  change length L D x = _
  unfold length
  rw [he]
  apply le_antisymm
  · exact Finset.sup_le fun a _ => (hv a).trans_le (box_coord u i j (e a))
  refine Finset.sup_le fun a _ => ?_
  obtain ⟨b,rfl⟩ := e.surjective a
  rw [← hv]
  exact le_sup (f := fun t => ((v j - v i) t).natAbs) (mem_univ b)

omit [Fintype A] in
theorem encode_injective (e : Fin D ≃ A) {u : W → A → ℕ}
    (h : ∀ i a, u i a < L) (hu : Function.Injective u) : Function.Injective (encode L e u) := by
  have hb (i : W) (a : Fin D) : (u i (e a) : ℤ).natAbs ≤ L := by
    have := h i (e a)
    omega
  intro i j he
  have hf := cube_injective (hb i) (hb j) he
  apply hu
  funext a
  obtain ⟨b,rfl⟩ := e.surjective a
  exact_mod_cast congrFun hf b

#print axioms length_iff
#print axioms distance_triangle
#print axioms encode_isometry

end
end RailBridge.Digits
