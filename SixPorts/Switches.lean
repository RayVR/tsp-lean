import SixPorts.Linear

/-!
# Free three-valued coordinates

A function `g : I → Fin 3` with the uniform law gives independent bits `bit g i`
that are `1` with probability `2/3`. The averaging lemma replaces one coordinate
of `g` by its three values.
-/

namespace RailBridge.Trail

noncomputable section

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The bit of the coordinate `i`: `0` if `g i = 0`, and `1` for the other two values. -/
def bit (g : I → Fin 3) (i : I) : ZMod 2 := if g i = 0 then 0 else 1

/-- The permutation of `I → Fin 3` that adds `t` to the coordinate `i`. -/
def shift (i : I) (t : Fin 3) : (I → Fin 3) ≃ (I → Fin 3) where
  toFun g := Function.update g i (g i + t)
  invFun g := Function.update g i (g i - t)
  left_inv g := by simp
  right_inv g := by simp

omit [Fintype I] in
/-- The sum of the three updates of the coordinate `i` is a sum over the shifts of `g i`. -/
theorem sum_update_eq_sum_shift (f : (I → Fin 3) → ℝ) (i : I) (g : I → Fin 3) :
    f (Function.update g i 0) + f (Function.update g i 1) + f (Function.update g i 2)
      = ∑ t : Fin 3, f (Function.update g i (g i + t)) :=
  calc f (Function.update g i 0) + f (Function.update g i 1) + f (Function.update g i 2)
      = ∑ t : Fin 3, f (Function.update g i t) :=
        (Fin.sum_univ_three (fun t => f (Function.update g i t))).symm
    _ = ∑ t : Fin 3, f (Function.update g i (g i + t)) :=
        (Equiv.sum_comp (Equiv.addLeft (g i)) (fun t => f (Function.update g i t))).symm

/-- The sum over all `g` of the three updates of the coordinate `i` is three times the sum. -/
theorem sum_update_three (f : (I → Fin 3) → ℝ) (i : I) :
    ∑ g : I → Fin 3,
        (f (Function.update g i 0) + f (Function.update g i 1) + f (Function.update g i 2))
      = 3 * ∑ g : I → Fin 3, f g :=
  calc ∑ g : I → Fin 3,
        (f (Function.update g i 0) + f (Function.update g i 1) + f (Function.update g i 2))
      = ∑ g : I → Fin 3, ∑ t : Fin 3, f (Function.update g i (g i + t)) :=
        Finset.sum_congr rfl (fun g _ => sum_update_eq_sum_shift f i g)
    _ = ∑ t : Fin 3, ∑ g : I → Fin 3, f (Function.update g i (g i + t)) := Finset.sum_comm
    _ = ∑ _t : Fin 3, ∑ g : I → Fin 3, f g :=
        Finset.sum_congr rfl (fun t _ => Equiv.sum_comp (shift i t) f)
    _ = 3 * ∑ g : I → Fin 3, f g := by simp

/-- Averaging lemma: a sum over `g` is the sum of the averages over the three values
of the coordinate `i`. -/
theorem sum_eq_sum_avg (f : (I → Fin 3) → ℝ) (i : I) :
    ∑ g : I → Fin 3, f g
      = ∑ g : I → Fin 3,
          (f (Function.update g i 0) + f (Function.update g i 1)
            + f (Function.update g i 2)) / 3 := by
  rw [← Finset.sum_div, sum_update_three f i]
  ring

end

end RailBridge.Trail

/-!
# Payoff sums for one free coordinate

`zeroPay x` is `2` if `x = 0` and `-1` if `x = 1`. The lemmas give the sum of
`zeroPay` over all `g : I → Fin 3` for a bit that contains the free bit `bit g i`.
-/

namespace RailBridge.Trail

noncomputable section

variable {I : Type} [DecidableEq I]

/-- The payoff of a bit: `2` for the value `0`, and `-1` for the value `1`. -/
def zeroPay (x : ZMod 2) : ℝ := if x = 0 then 2 else -1

theorem zeroPay_zero : zeroPay 0 = 2 := by simp [zeroPay]

theorem zeroPay_one : zeroPay 1 = -1 := by simp [zeroPay]

theorem bit_update_zero (g : I → Fin 3) (i : I) : bit (Function.update g i 0) i = 0 := by
  simp [bit]

theorem bit_update_of_ne (g : I → Fin 3) (i : I) {t : Fin 3} (ht : t ≠ 0) :
    bit (Function.update g i t) i = 1 := by
  simp [bit, ht]

theorem bit_update_one (g : I → Fin 3) (i : I) : bit (Function.update g i 1) i = 1 :=
  bit_update_of_ne g i (by decide)

theorem bit_update_two (g : I → Fin 3) (i : I) : bit (Function.update g i 2) i = 1 :=
  bit_update_of_ne g i (by decide)

/-- The average payoff of `c + b` over the three values of the free bit `b`. -/
theorem zeroPay_avg (c : ZMod 2) :
    (zeroPay (c + 0) + zeroPay (c + 1) + zeroPay (c + 1)) / 3 = if c = 0 then 0 else 1 := by
  have hc : c = 0 ∨ c = 1 := by
    revert c
    decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hc with rfl | rfl
  · rw [add_zero, zero_add, zeroPay_zero, zeroPay_one, if_pos (rfl : (0 : ZMod 2) = 0)]
    norm_num
  · rw [add_zero, h11, zeroPay_one, zeroPay_zero, if_neg (one_ne_zero : (1 : ZMod 2) ≠ 0)]
    norm_num

/-- The payoff of the free bit has sum zero. -/
theorem sum_zeroPay_bit [Fintype I] (i : I) :
    ∑ g : I → Fin 3, zeroPay (bit g i) = 0 := by
  refine (sum_eq_sum_avg (fun g => zeroPay (bit g i)) i).trans ?_
  refine Finset.sum_eq_zero fun g _ => ?_
  simp only [bit_update_zero, bit_update_one, bit_update_two, zeroPay_zero, zeroPay_one]
  norm_num

/-- If `f` does not depend on the coordinate `i`, the payoff sum of `f g + bit g i`
is the number of the `g` with `f g = 1`. -/
theorem sum_zeroPay_add_bit [Fintype I] (f : (I → Fin 3) → ZMod 2) (i : I)
    (hf : ∀ g t, f (Function.update g i t) = f g) :
    ∑ g : I → Fin 3, zeroPay (f g + bit g i)
      = ∑ g : I → Fin 3, (if f g = 0 then (0 : ℝ) else 1) := by
  refine (sum_eq_sum_avg (fun g => zeroPay (f g + bit g i)) i).trans ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [hf, bit_update_zero, bit_update_one, bit_update_two]
  exact zeroPay_avg (f g)

/-- If `f` does not depend on the coordinate `i`, the payoff sum of `f g + bit g i`
is between zero and the number of functions. -/
theorem sum_zeroPay_add_bit_bounds [Fintype I] (f : (I → Fin 3) → ZMod 2) (i : I)
    (hf : ∀ g t, f (Function.update g i t) = f g) :
    0 ≤ ∑ g : I → Fin 3, zeroPay (f g + bit g i) ∧
      ∑ g : I → Fin 3, zeroPay (f g + bit g i) ≤ (Fintype.card (I → Fin 3) : ℝ) := by
  rw [sum_zeroPay_add_bit f i hf]
  constructor
  · exact Finset.sum_nonneg fun g _ => by split_ifs <;> norm_num
  · calc ∑ g : I → Fin 3, (if f g = 0 then (0 : ℝ) else 1)
        ≤ ∑ _g : I → Fin 3, (1 : ℝ) :=
          Finset.sum_le_sum fun g _ => by split_ifs <;> norm_num
      _ = (Fintype.card (I → Fin 3) : ℝ) := by simp

/-- If a change of the coordinate `i` changes `z` by the change of the free bit,
the payoff sum of `z` is between zero and the number of functions. -/
theorem sum_zeroPay_bounds_of_update [Fintype I] (z : (I → Fin 3) → ZMod 2) (i : I)
    (hz : ∀ g t, z (Function.update g i t)
      = z g + bit g i + bit (Function.update g i t) i) :
    0 ≤ ∑ g : I → Fin 3, zeroPay (z g) ∧
      ∑ g : I → Fin 3, zeroPay (z g) ≤ (Fintype.card (I → Fin 3) : ℝ) := by
  have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
  have hf : ∀ g t, z (Function.update g i t) + bit (Function.update g i t) i
      = z g + bit g i := by
    intro g t
    rw [hz g t]
    exact h2 _ _
  have e : ∑ g : I → Fin 3, zeroPay (z g)
      = ∑ g : I → Fin 3, zeroPay (z g + bit g i + bit g i) :=
    Finset.sum_congr rfl fun g _ => by rw [h2]
  rw [e]
  exact sum_zeroPay_add_bit_bounds (fun g => z g + bit g i) i hf

end

end RailBridge.Trail

/-!
# Reset of the active comparisons

A switch family gives, for each active site `i`, a row `s i` that changes only the
comparison `d i` and keeps the boundary. `reset` uses the switches to replace each
active comparison by the free bit `bit g i`.
-/

namespace RailBridge.Trail

noncomputable section

variable {L V K : Type} [AddCommGroup L] [Module (ZMod 2) L] [DecidableEq V]

/-- A switch family for the boundary map `x`, the marked comparisons `d` and the second
comparisons `y`. A site is active if `y i` is zero on the common kernel of all `d j`. -/
structure Switches (x : L →ₗ[ZMod 2] (K → ZMod 2)) (d y : V → L →ₗ[ZMod 2] ZMod 2) where
  active : Finset V
  ker : ∀ i, i ∈ active ↔ (∀ r, (∀ j, d j r = 0) → y i r = 0)
  s : V → L
  boundary : ∀ i ∈ active, x (s i) = 0
  diag : ∀ i ∈ active, ∀ j, d j (s i) = if j = i then 1 else 0
  normal : ∀ i ∈ active, y i (s i) = 0

namespace Switches

variable {x : L →ₗ[ZMod 2] (K → ZMod 2)} {d y : V → L →ₗ[ZMod 2] ZMod 2}
variable (T : Switches x d y)

/-- The row `r` with each active comparison `d i` replaced by `bit g i`. -/
def reset (r : L) (g : V → Fin 3) : L :=
  r + ∑ i ∈ T.active, (d i r + bit g i) • T.s i

/-- The reset does not change the boundary. -/
theorem reset_boundary (r : L) (g : V → Fin 3) : x (T.reset r g) = x r := by
  have h : ∑ i ∈ T.active, x ((d i r + bit g i) • T.s i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [map_smul, T.boundary i hi, smul_zero]
  unfold reset
  rw [map_add, map_sum, h, add_zero]

/-- After the reset, an active comparison is the free bit. The others do not change. -/
theorem reset_d (r : L) (g : V → Fin 3) (j : V) :
    d j (T.reset r g) = if j ∈ T.active then bit g j else d j r := by
  have h2 : ∀ a b : ZMod 2, a + (a + b) = b := by decide
  have h : ∀ i ∈ T.active, d j ((d i r + bit g i) • T.s i)
      = if j = i then d i r + bit g i else 0 := by
    intro i hi
    rw [map_smul, T.diag i hi j, smul_eq_mul, mul_ite, mul_one, mul_zero]
  unfold reset
  rw [map_add, map_sum, Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hj
  · exact h2 _ _
  · exact add_zero _

/-- A change of the coordinate `i` of `g` adds a multiple of the switch `s i`. -/
theorem reset_update (r : L) (g : V → Fin 3) {i : V} (hi : i ∈ T.active) (t : Fin 3) :
    T.reset r (Function.update g i t)
      = T.reset r g + (bit g i + bit (Function.update g i t) i) • T.s i := by
  have h3 : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
  have hp : ∀ j ∈ T.active, (d j r + bit (Function.update g i t) j) • T.s j
      = (d j r + bit g j) • T.s j
        + (if j = i then (bit g i + bit (Function.update g i t) i) • T.s i else 0) := by
    intro j _
    by_cases h : j = i
    · rw [h, if_pos (rfl : i = i), ← add_smul, h3]
    · have hb : bit (Function.update g i t) j = bit g j := by simp [bit, h]
      rw [if_neg h, add_zero, hb]
  unfold reset
  rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hi]
  exact (add_assoc _ _ _).symm

/-- The reset does not change `y i` if `y i` is zero on each active switch. -/
theorem reset_y (r : L) (g : V → Fin 3) (i : V)
    (h : ∀ j ∈ T.active, y i (T.s j) = 0) : y i (T.reset r g) = y i r := by
  have h0 : ∑ j ∈ T.active, y i ((d j r + bit g j) • T.s j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [map_smul, h j hj, smul_zero]
  unfold reset
  rw [map_add, map_sum, h0, add_zero]

end Switches

end

end RailBridge.Trail

#print axioms RailBridge.Trail.Switches.reset_boundary
#print axioms RailBridge.Trail.Switches.reset_d
#print axioms RailBridge.Trail.Switches.reset_update
#print axioms RailBridge.Trail.Switches.reset_y

/-!
# Payoff sums at an active site

For a switch family `T`, a row `r` and an active site `i`, the sums over all
`g : V → Fin 3` of the payoffs of `T.reset r g` have the correct signs.
-/

namespace RailBridge.Trail

noncomputable section

variable {L V K : Type} [AddCommGroup L] [Module (ZMod 2) L] [DecidableEq V]

namespace Switches

variable {x : L →ₗ[ZMod 2] (K → ZMod 2)} {d y : V → L →ₗ[ZMod 2] ZMod 2}
variable (T : Switches x d y)

/-- The site `i` is fixed if `y i` is zero on each active switch. -/
def fixed (i : V) : Prop := ∀ j ∈ T.active, y i (T.s j) = 0

private theorem eq_one_of_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

/-- The effect on `y i` of a change of the coordinate `j` of `g`, for an active `j`. -/
theorem y_reset_update (r : L) (g : V → Fin 3) (i : V) {j : V} (hj : j ∈ T.active)
    (t : Fin 3) :
    y i (T.reset r (Function.update g j t))
      = y i (T.reset r g) + (bit g j + bit (Function.update g j t) j) * y i (T.s j) := by
  rw [T.reset_update r g hj t, map_add, map_smul, smul_eq_mul]

/-- The payoff of the marked comparison at an active site has sum zero. -/
theorem sum_d_active [Fintype V] (r : L) {i : V} (hi : i ∈ T.active) :
    ∑ g : V → Fin 3, zeroPay (d i (T.reset r g)) = 0 := by
  have hd : ∀ g : V → Fin 3, d i (T.reset r g) = bit g i := fun g => by
    rw [T.reset_d r g i, if_pos hi]
  simp only [hd]
  exact sum_zeroPay_bit i

/-- The payoff of the comparison `y i + d i` at an active site has a nonnegative sum. -/
theorem sum_other_active [Fintype V] (r : L) {i : V} (hi : i ∈ T.active) :
    0 ≤ ∑ g : V → Fin 3, zeroPay (y i (T.reset r g) + d i (T.reset r g)) := by
  have hd : ∀ g : V → Fin 3, d i (T.reset r g) = bit g i := fun g => by
    rw [T.reset_d r g i, if_pos hi]
  have hf : ∀ (g : V → Fin 3) (t : Fin 3),
      y i (T.reset r (Function.update g i t)) = y i (T.reset r g) := by
    intro g t
    rw [T.y_reset_update r g i hi t, T.normal i hi, mul_zero, add_zero]
  simp only [hd]
  exact (sum_zeroPay_add_bit_bounds (fun g => y i (T.reset r g)) i hf).1

open Classical in
/-- The payoff sum of the comparison `y i`: it is the payoff of `y i r` at each `g` if
the site is fixed, and it is nonnegative if the site is not fixed. -/
theorem sum_y_active [Fintype V] (r : L) (i : V) :
    (Fintype.card (V → Fin 3) : ℝ) * (if T.fixed i then zeroPay (y i r) else 0)
      ≤ ∑ g : V → Fin 3, zeroPay (y i (T.reset r g)) := by
  by_cases hfix : T.fixed i
  · have h : ∀ g : V → Fin 3, y i (T.reset r g) = y i r := fun g =>
      T.reset_y r g i hfix
    rw [if_pos hfix]
    simp only [h]
    exact le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  · have hex : ∃ j ∈ T.active, y i (T.s j) ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hfix hc
    obtain ⟨j, hj, hne⟩ := hex
    have h1 : y i (T.s j) = 1 := eq_one_of_ne_zero _ hne
    have hz : ∀ (g : V → Fin 3) (t : Fin 3),
        y i (T.reset r (Function.update g j t))
          = y i (T.reset r g) + bit g j + bit (Function.update g j t) j := by
      intro g t
      rw [T.y_reset_update r g i hj t, h1, mul_one]
      exact (add_assoc _ _ _).symm
    rw [if_neg hfix, mul_zero]
    exact (sum_zeroPay_bounds_of_update (fun g => y i (T.reset r g)) j hz).1

end Switches

end

end RailBridge.Trail

#print axioms RailBridge.Trail.Switches.sum_d_active
#print axioms RailBridge.Trail.Switches.sum_other_active
#print axioms RailBridge.Trail.Switches.sum_y_active

/-!
# Normalization of the second comparisons

Scope: one existence result for boundary prices. Each second comparison `y i` is kept or
replaced by `y i + d i`. The new family `z` has a switch family for `x` and `d`.

* For an active site `i`, `exists_switch` gives the row `s i`.
* If `y i (s i) = 1`, the choice `z i = y i + d i` gives `z i (s i) = 0`.
* `z i` and `y i` are equal on the common kernel of all `d j`. Thus the active sites of
  `z` are the active sites of `y`.
-/

namespace RailBridge.Trail

local notation "F" => ZMod 2

/-- A choice `z i ∈ {y i, y i + d i}` for which a switch family exists.

`H` is the hypothesis of `exists_switch`. The result gives the family `z` and a switch
family for the boundary map `x`, the marked comparisons `d` and the comparisons `z`. -/
theorem exists_normalized_switches {L V K : Type} [AddCommGroup L] [Module F L]
    [Fintype V] [DecidableEq V] [Fintype K]
    (x : L →ₗ[F] (K → F)) (d y : V → L →ₗ[F] F)
    (H : ∀ (a b : V → F) (c : K → F),
      (∀ r : L, (∑ i, (a i * d i r + b i * y i r)) + ∑ j, c j * x r j = 0) →
        ∃ s : L, x s = c ∧ (∀ i, d i s = b i) ∧ ∀ i, y i s = a i) :
    ∃ z : V → L →ₗ[F] F, (∀ i, z i = y i ∨ z i = y i + d i) ∧ Nonempty (Switches x d z) := by
  classical
  have key : ∀ a : F, a ≠ 0 → a + 1 = 0 := by decide
  have hex : ∀ i : V, ∃ s : L, (∀ r : L, (∀ j, d j r = 0) → y i r = 0) →
      (x s = 0 ∧ ∀ j, d j s = if j = i then 1 else 0) := by
    intro i
    by_cases h : ∀ r : L, (∀ j, d j r = 0) → y i r = 0
    · obtain ⟨s, h1, h2, -⟩ := exists_switch x d y H i h
      exact ⟨s, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose s hs using hex
  have hzex : ∀ i : V, ∃ zi : L →ₗ[F] F, (zi = y i ∨ zi = y i + d i) ∧
      (d i (s i) = 1 → zi (s i) = 0) := by
    intro i
    by_cases h : y i (s i) = 0
    · exact ⟨y i, Or.inl rfl, fun _ => h⟩
    · refine ⟨y i + d i, Or.inr rfl, fun hd => ?_⟩
      rw [LinearMap.add_apply, hd]
      exact key _ h
  choose z hz1 hz2 using hzex
  have hzy : ∀ (i : V) (r : L), (∀ j, d j r = 0) → z i r = y i r := by
    intro i r hr
    rcases hz1 i with h | h
    · rw [h]
    · rw [h, LinearMap.add_apply, hr i, add_zero]
  have hmem : ∀ i : V,
      i ∈ Finset.filter (fun i : V => ∀ r : L, (∀ j, d j r = 0) → y i r = 0) Finset.univ ↔
        ∀ r : L, (∀ j, d j r = 0) → y i r = 0 := by
    intro i
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  refine ⟨z, hz1, ⟨{
    active := Finset.filter (fun i : V => ∀ r : L, (∀ j, d j r = 0) → y i r = 0) Finset.univ
    ker := ?_
    s := s
    boundary := ?_
    diag := ?_
    normal := ?_ }⟩⟩
  · intro i
    constructor
    · intro hi r hr
      exact (hzy i r hr).trans ((hmem i).1 hi r hr)
    · intro h
      exact (hmem i).2 fun r hr => (hzy i r hr).symm.trans (h r hr)
  · intro i hi
    exact (hs i ((hmem i).1 hi)).1
  · intro i hi j
    exact (hs i ((hmem i).1 hi)).2 j
  · intro i hi
    refine hz2 i ?_
    rw [(hs i ((hmem i).1 hi)).2 i, if_pos rfl]

#print axioms exists_normalized_switches

end RailBridge.Trail
