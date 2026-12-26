import DigitDistance

/-!
# A fixed set of translations in a cyclic group

The steps add a signed sum of powers of the base. The same set
of steps applies at each residue. For D digits it has 3^D elements
when the stationary step is included.
-/

namespace RailBridge.Digits
open Finset
noncomputable section

variable {D L : ℕ}

/-- Include the zero step to simplify estimates on walks. -/
def shifts (L D : ℕ) : Finset (ZMod ((2*L+1)^D)) :=
  univ.image fun v : Fin D → Fin 3 => project L (fun i => ((v i).val : ℤ) - 1)

theorem mem_shifts (L D : ℕ) (z : ZMod ((2*L+1)^D)) :
    z ∈ shifts L D ↔ length L D z ≤ 1 := by
  rw [length_iff]
  constructor
  · intro h
    obtain ⟨v,_,hv⟩ := mem_image.mp h
    refine ⟨_,hv,fun i => ?_⟩
    have := (v i).isLt
    omega
  rintro ⟨v,hv,hd⟩
  let t (i : Fin D) : Fin 3 := ⟨(v i + 1).toNat,by have := hd i; omega⟩
  refine mem_image.mpr ⟨t,mem_univ _,?_⟩
  have he : (fun i => ((t i).val : ℤ) - 1) = v := by
    funext i
    simp only [t]
    have := hd i
    omega
  rw [he,hv]

theorem shifts_card (hL : 0 < L) (D : ℕ) : (shifts L D).card = 3^D := by
  have hv (v : Fin D → Fin 3) (i) : (((v i).val : ℤ) - 1).natAbs ≤ L := by
    have := (v i).isLt
    omega
  unfold shifts
  rw [card_image_of_injective]
  · simp [Fintype.card_fun]
  intro v w he
  have hvw := cube_injective (hv v) (hv w) he
  funext i
  have := congrFun hvw i
  exact Fin.ext (by omega)

/-- A shift changes the distance by at most one. -/
theorem step_le (x : ZMod ((2*L+1)^D)) {z : ZMod ((2*L+1)^D)} (hz : z ∈ shifts L D) :
    distance L D x (x+z) ≤ 1 := by
  rw [distance,add_sub_cancel_left]
  exact (mem_shifts L D z).mp hz

/-- The height bound on the fixed shifts implies the bound for each pair. -/
theorem shift_lipschitz (F : ZMod ((2*L+1)^D) → ℤ)
    (hu : ∀ x, ∀ z ∈ shifts L D, F x ≤ F (x+z) + 1)
    (x y : ZMod ((2*L+1)^D)) : F x ≤ F y + distance L D x y := by
  suffices ∀ n : ℕ, distance L D x y ≤ n → F x ≤ F y + n from this _ le_rfl
  intro n
  induction n generalizing x with
  | zero =>
    intro hd
    obtain ⟨v,hv,hb⟩ := (length_iff L D (y-x) 0).mp hd
    have he : v = 0 := by
      funext i
      have := hb i
      simp only [Pi.zero_apply]
      omega
    have hy : y = x := sub_eq_zero.mp (by rw [← hv,he]; simp [project])
    simp [hy]
  | succ n ih =>
    intro hd
    obtain ⟨v,hv,hb⟩ := (length_iff L D (y-x) (n+1)).mp hd
    let w (i) := if v i < 0 then (-1 : ℤ) else if 0 < v i then 1 else 0
    have hw : project L w ∈ shifts L D := by
      rw [mem_shifts,length_iff]
      refine ⟨w,rfl,fun i => ?_⟩
      unfold w
      split_ifs <;> omega
    have ht : distance L D (x + project L w) y ≤ n := by
      apply (length_iff _ _ _ _).mpr
      refine ⟨v-w,by rw [project_sub,hv,sub_add_eq_sub_sub],fun i => ?_⟩
      have := hb i
      simp only [Pi.sub_apply,w]
      split_ifs <;> omega
    have h₁ := hu x _ hw
    have h₂ := ih _ ht
    omega

#print axioms shifts_card
#print axioms shift_lipschitz

end
end RailBridge.Digits
