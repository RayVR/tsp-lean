import TripleStep

/-!
# Permutations of lanes

There is a central lane and one lane for each letter.
Two rotations through the center give two disjoint swaps.
One further cycle connects all lanes outside a specified pair.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

variable {K : Type} [DecidableEq K] {i j k : K}

/-- For distinct letters, the cycle i, center, j in this order. -/
def hub (i j : K) : Perm (Option K) :=
  swap (some i) none * swap none (some j)

theorem hub_center (h : i ≠ j) : hub i j none = some j := by
  simp [hub,swap_apply_of_ne_of_ne (show some j ≠ some i from by simp [Ne.symm h])]

theorem hub_start (h : i ≠ j) : hub i j (some i) = none := by
  simp [hub,swap_apply_of_ne_of_ne (b := some j) (show some i ≠ none by simp)
    (by simp [h])]

theorem hub_end (i j : K) : hub i j (some j) = some i := by
  simp [hub]

theorem hub_other (hi : k ≠ i) (hj : k ≠ j) : hub i j (some k) = some k := by
  simp [hub,swap_apply_def,hi,hj]

theorem hub_power (i j : K) : hub i j ^ 3 = 1 := by
  by_cases h : i = j
  · simp [h,hub,swap_comm (some j) none]
  apply Perm.ext
  rintro (_|k)
  · simp [pow_succ,hub_center h,hub_end i j,hub_start h]
  by_cases hi : k = i
  · subst k
    simp [pow_succ,hub_center h,hub_end i j,hub_start h]
  by_cases hj : k = j
  · subst k
    simp [pow_succ,hub_center h,hub_end i j,hub_start h]
  exact pow_apply_eq_self_of_apply_eq_self (hub_other hi hj) 3

theorem two_hubs (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    hub i k * hub i j = swap (some i) (some k) * swap none (some j) := by
  apply Perm.ext
  rintro (_|z)
  · simp [hub_center hij,hub_other hij.symm hjk,swap_apply_def,hij.symm,hjk]
  by_cases hi : z = i
  · subst z
    simp [hub_start hij,hub_center hik,swap_apply_def,hij]
  by_cases hj : z = j
  · subst z
    simp [hub_end i j,hub_start hik,swap_apply_def]
  by_cases hk : z = k
  · subst z
    simp [hub_other hi hj,hub_end i k,swap_apply_def,hi,hj]
  simp [hub_other hi hj,hub_other hi hk,swap_apply_def,hi,hj,hk]

variable [Fintype K]

/-- Omit the center and the specified pair. -/
def outside (i k : K) : Finset (Option K) :=
  ((univ.erase none).erase (some i)).erase (some k)

@[simp] theorem mem_outside {w : Option K} :
    w ∈ outside i k ↔ w ≠ some k ∧ w ≠ some i ∧ w ≠ none := by
  simp [outside]

/-- One cycle on the remaining letters. -/
def finish (i k : K) := (outside i k).exists_cycleOn.choose

theorem finish_cycle (i k : K) : (finish i k).IsCycleOn (outside i k) :=
  (outside i k).exists_cycleOn.choose_spec.1

theorem finish_fixes {w : Option K} (h : w ∉ outside i k) : finish i k w = w := by
  by_contra he
  exact h ((outside i k).exists_cycleOn.choose_spec.2 (mem_support.mpr he))

theorem finish_power (h : i ≠ k) : finish i k ^ (Fintype.card K - 2) = 1 := by
  have he : #(outside i k) = Fintype.card K - 2 := by
    unfold outside
    rw [card_erase_of_mem (by simp [h.symm]),card_erase_of_mem (by simp),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option]
    omega
  rw [← he]
  apply Perm.ext
  intro w
  by_cases hw : w ∈ outside i k
  · exact (finish_cycle i k).pow_card_apply hw
  exact pow_apply_eq_self_of_apply_eq_self (finish_fixes hw) _

#print axioms two_hubs
#print axioms finish_power

end
end RailBridge.Lanes
