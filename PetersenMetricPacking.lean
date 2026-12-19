import PetersenMatchingSplit
import PetersenSeventeen
import TriangleRetain
import TriangleHamiltonian
import TriangleLowerLoad
import WalkPeriods

/-!
# The optimal load on uniform Petersen expansions

One step permits one more even rail. With two or more steps,
a full connector costs no more than one more even rail.
-/

namespace Petersen

open Finset FractionalCuts RailBridge RailBridge.Subdivision RailMixture TSPRealTours

noncomputable section

variable {n : ℕ} {r : Subdivision.City Edge n}
    {x : Subdivision.City Edge n → Subdivision.City Edge n → ℝ}

theorem expansion_size (n : ℕ) : 3 ≤ Fintype.card (Subdivision.City Edge n) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

theorem price_lower (hn : 0 < n) (hx : SubtourFeasible x) (hv : Value r rotor x)
    (f : Subdivision.City Edge n → Subdivision.City Edge n → ℕ)
    (hs : ∀ u v, f u v = f v u) (hsupp : ∀ u v, 0 < f u v → 0 < x u v)
    (hcut : ∀ z, PathSubtour.Nonconstant z →
      2 ≤ railCut f z ∧ Even (railCut f z)) :
    5 * (4 * n + 6) + min n 2 ≤ ∑ i, railPrice rotor f i :=
  no_cycle_railPrice hn (expansion_size n) rotor_ne (no_two_cycle rotor_ne rotor_three)
    rotor_three hv hx (by decide) (fun _ => matching_split_outside) hs hsupp hcut

/-- Thirty walks give equality for one step.
For longer rails, each of the six matchings gives five blocks of copies. -/
theorem optimal_packing (hn : 0 < n) (hx : SubtourFeasible x) (hv : Value r rotor x) :
    let m := if n = 1 then 30 else 30 * (n + 2)
    WalkPacking x m ((m : ℝ) * ((5 * (4 * n + 6) + min n 2 : ℕ) : ℝ) /
      (15 * (n + 2))) := by
  dsimp only
  by_cases h : n = 1
  · subst n
    norm_num
    convert Seventeen.seventeen_packing (rails_cover 1) (rails_length 1) hx hv using 1
    norm_num
  rw [if_neg h, min_eq_right (by omega : 2 ≤ n)]
  obtain ⟨D,hD,hcount⟩ := cover_two
  have hp := retain_one_packing hn rotor_ne rotor_three hv hx (d := 5)
    (by decide) D hD hcount (fun j _ hi => matching_restore (hD j) hi)
  convert hp using 1
  · ring
  · push_cast
    field_simp
    ring

#print axioms price_lower
#print axioms optimal_packing

/-- At the sharp ratio, each individual cap has integral total load. -/
theorem petersen_load_even (hn : 0 < n) (hx : SubtourFeasible x) (hv : Value r rotor x)
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C) (hw : WalkPacking x m C)
    (hlim : 15 * (C * (n + 2)) ≤ m * ((5 * (4 * n + 6) + min n 2 : ℕ) : ℝ)) :
    15 * (C * (n + 2)) = m * ((5 * (4 * n + 6) + min n 2 : ℕ) : ℝ) ∧
      ∃ a : ℕ, C = 2 * a := by
  obtain ⟨hl,he⟩ := railPrice_saturation hn (expansion_size n) rotor_ne
    (no_two_cycle rotor_ne rotor_three) hv hx (price_lower hn hx hv) hC hw
  rw [show Fintype.card Edge = 15 by decide,
    show ((15 : ℕ) : ℝ) = 15 by norm_num] at hl he
  have h := le_antisymm hlim hl
  exact ⟨h,he h.symm⟩

/-- The smallest positive list of optimal support walks has thirty members. -/
theorem one_step_count {r : Subdivision.City Edge 1}
    {x : Subdivision.City Edge 1 → Subdivision.City Edge 1 → ℝ}
    (hx : SubtourFeasible x) (hv : Value r rotor x) (m : ℕ) :
    WalkPacking x m (m * (17 / 15 : ℝ)) ↔ 30 ∣ m := by
  constructor
  · intro hw
    obtain ⟨_,a,ha⟩ := petersen_load_even (by decide) hx hv (by positivity) hw
      (by norm_num; linarith)
    have he : 17 * m = 30 * a := by
      have : 17 * (m : ℝ) = 30 * (a : ℝ) := by linarith
      exact_mod_cast this
    omega
  rintro ⟨t,rfl⟩
  have h : WalkPacking x 30 34 := by
    convert Seventeen.seventeen_packing (rails_cover 1) (rails_length 1) hx hv using 1
    norm_num
  induction t with
  | zero =>
    simp only [Nat.mul_zero, Nat.cast_zero, zero_mul]
    exact ⟨fun _ _ _ => 0, fun _ _ _ => rfl, fun j => Fin.elim0 j, by simp⟩
  | succ t ih =>
    rw [Nat.mul_succ]
    convert ih.add h using 1
    push_cast
    ring

#print axioms one_step_count

end

end Petersen
