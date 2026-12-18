import LayerCapacity
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Alternating exchanges between permutation layers

An invariant set lets two permutation layers exchange their outgoing arcs.
The exchange preserves each ordered arc count and can balance cut departures.
-/

namespace FractionalCuts

open Finset
open Equiv.Perm

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The alternating permutation from `P` to `Q` preserves this set. -/
def ExchangeInvariant (P Q : Equiv.Perm V) (A : Finset V) : Prop :=
  ∀ x, x ∈ A ↔ (Q⁻¹ * P) x ∈ A

private def leftRaw (P Q : Equiv.Perm V) (A : Finset V) (x : V) : V :=
  if x ∈ A then Q x else P x

private def rightRaw (P Q : Equiv.Perm V) (A : Finset V) (x : V) : V :=
  if x ∈ A then P x else Q x

omit [Fintype V] in
private theorem leftRaw_injective {P Q : Equiv.Perm V} {A : Finset V}
    (hA : ExchangeInvariant P Q A) : Function.Injective (leftRaw P Q A) := by
  intro x y hxy
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · exact Q.injective (by simpa [leftRaw, hx, hy] using hxy)
  · have h : x = (Q⁻¹ * P) y := by
      apply Q.injective
      simpa [leftRaw, hx, hy, mul_apply] using hxy
    have hry : (Q⁻¹ * P) y ∉ A := fun hry => hy ((hA y).mpr hry)
    exact (hry (h ▸ hx)).elim
  · have h : (Q⁻¹ * P) x = y := by
      apply Q.injective
      simpa [leftRaw, hx, hy, mul_apply] using hxy
    have hrx : (Q⁻¹ * P) x ∉ A := fun hrx => hx ((hA x).mpr hrx)
    exact ((h ▸ hrx) hy).elim
  · exact P.injective (by simpa [leftRaw, hx, hy] using hxy)

omit [Fintype V] in
private theorem rightRaw_injective {P Q : Equiv.Perm V} {A : Finset V}
    (hA : ExchangeInvariant P Q A) : Function.Injective (rightRaw P Q A) := by
  intro x y hxy
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · exact P.injective (by simpa [rightRaw, hx, hy] using hxy)
  · have h : (Q⁻¹ * P) x = y := by
      apply Q.injective
      simpa [rightRaw, hx, hy, mul_apply] using hxy
    have hrx : (Q⁻¹ * P) x ∈ A := (hA x).mp hx
    exact (hy (h ▸ hrx)).elim
  · have h : x = (Q⁻¹ * P) y := by
      apply Q.injective
      simpa [rightRaw, hx, hy, mul_apply] using hxy
    have hry : (Q⁻¹ * P) y ∈ A := (hA y).mp hy
    exact ((h ▸ hx) hry).elim
  · exact Q.injective (by simpa [rightRaw, hx, hy] using hxy)

/-- The first layer after an alternating exchange. -/
def exchangeLeft (P Q : Equiv.Perm V) (A : Finset V)
    (hA : ExchangeInvariant P Q A) : Equiv.Perm V :=
  Equiv.ofBijective (leftRaw P Q A)
    ⟨leftRaw_injective hA, Finite.injective_iff_surjective.mp (leftRaw_injective hA)⟩

/-- The second layer after an alternating exchange. -/
def exchangeRight (P Q : Equiv.Perm V) (A : Finset V)
    (hA : ExchangeInvariant P Q A) : Equiv.Perm V :=
  Equiv.ofBijective (rightRaw P Q A)
    ⟨rightRaw_injective hA, Finite.injective_iff_surjective.mp (rightRaw_injective hA)⟩

@[simp]
theorem exchangeLeft_apply (P Q : Equiv.Perm V) (A : Finset V)
    (hA : ExchangeInvariant P Q A) (x : V) :
    exchangeLeft P Q A hA x = if x ∈ A then Q x else P x := rfl

@[simp]
theorem exchangeRight_apply (P Q : Equiv.Perm V) (A : Finset V)
    (hA : ExchangeInvariant P Q A) (x : V) :
    exchangeRight P Q A hA x = if x ∈ A then P x else Q x := rfl

/-- An exchange preserves the combined count of each ordered arc. -/
theorem exchange_arc_count (P Q : Equiv.Perm V) (A : Finset V)
    (hA : ExchangeInvariant P Q A) (i j : V) :
    (if exchangeLeft P Q A hA i = j then 1 else 0) +
        (if exchangeRight P Q A hA i = j then 1 else 0) =
      (if P i = j then 1 else 0) + (if Q i = j then 1 else 0) := by
  by_cases hi : i ∈ A <;> simp [hi, add_comm]

omit [Fintype V] in
@[simp]
theorem mem_departureSet {P : Equiv.Perm V} {S : Finset V} {i : V} :
    i ∈ departureSet P S ↔ i ∈ S ∧ P i ∉ S := by
  simp [departureSet]

omit [Fintype V] in
theorem departureSet_eq_empty_of_count_eq_zero {P : Equiv.Perm V} {S : Finset V}
    (h : departureCount P S = 0) : departureSet P S = ∅ := by
  exact card_eq_zero.mp h

theorem exchangeLeft_departureSet (P Q : Equiv.Perm V) (A S : Finset V)
    (hA : ExchangeInvariant P Q A) (hP : departureCount P S = 0) :
    departureSet (exchangeLeft P Q A hA) S = departureSet Q S ∩ A := by
  have hPempty := departureSet_eq_empty_of_count_eq_zero hP
  ext i
  by_cases hiA : i ∈ A
  · simp [mem_departureSet, hiA]
  · have hPi : i ∈ S → P i ∈ S := by
      intro hiS
      by_contra hPi
      have : i ∈ departureSet P S := mem_departureSet.mpr ⟨hiS, hPi⟩
      rw [hPempty] at this
      exact not_mem_empty i this
    simpa [mem_departureSet, hiA] using hPi

theorem exchangeRight_departureSet (P Q : Equiv.Perm V) (A S : Finset V)
    (hA : ExchangeInvariant P Q A) (hP : departureCount P S = 0) :
    departureSet (exchangeRight P Q A hA) S = departureSet Q S \ A := by
  have hPempty := departureSet_eq_empty_of_count_eq_zero hP
  ext i
  by_cases hiA : i ∈ A
  · have hPi : i ∈ S → P i ∈ S := by
      intro hiS
      by_contra hPi
      have : i ∈ departureSet P S := mem_departureSet.mpr ⟨hiS, hPi⟩
      rw [hPempty] at this
      exact not_mem_empty i this
    simpa [mem_departureSet, hiA] using hPi
  · simp [mem_departureSet, hiA]

/-- A proper split of the departing arcs balances two permutation layers. -/
theorem exchange_strictly_balances (P Q : Equiv.Perm V) (A S : Finset V)
    (hA : ExchangeInvariant P Q A) (hP : departureCount P S = 0)
    (hin : (departureSet Q S ∩ A).Nonempty)
    (hout : (departureSet Q S \ A).Nonempty) :
    0 < departureCount (exchangeLeft P Q A hA) S ∧
      0 < departureCount (exchangeRight P Q A hA) S ∧
      departureCount (exchangeLeft P Q A hA) S ^ 2 +
          departureCount (exchangeRight P Q A hA) S ^ 2 <
        departureCount P S ^ 2 + departureCount Q S ^ 2 := by
  have hleft := congrArg card (exchangeLeft_departureSet P Q A S hA hP)
  have hright := congrArg card (exchangeRight_departureSet P Q A S hA hP)
  have hparts := card_sdiff_add_card_inter (departureSet Q S) A
  have hli : 0 < (departureSet Q S ∩ A).card := card_pos.mpr hin
  have hri : 0 < (departureSet Q S \ A).card := card_pos.mpr hout
  unfold departureCount at hleft hright hP ⊢
  rw [hleft, hright, hP]
  constructor
  · exact hli
  constructor
  · exact hri
  nlinarith

/-- The orbit of a point for a specified permutation. -/
def cycleSet (R : Equiv.Perm V) (x : V) : Finset V :=
  univ.filter fun y => R.SameCycle x y

@[simp]
theorem mem_cycleSet {R : Equiv.Perm V} {x y : V} :
    y ∈ cycleSet R x ↔ R.SameCycle x y := by
  simp [cycleSet]

theorem cycleSet_invariant (P Q : Equiv.Perm V) (x : V) :
    ExchangeInvariant P Q (cycleSet (Q⁻¹ * P) x) := by
  intro y
  simp only [mem_cycleSet]
  exact sameCycle_apply_right.symm

/-- No alternating exchange can decrease the squared departure sum. -/
def PairDepartureMinimal (P Q : Equiv.Perm V) (S : Finset V) : Prop :=
  ∀ A (hA : ExchangeInvariant P Q A),
    departureCount P S ^ 2 + departureCount Q S ^ 2 ≤
      departureCount (exchangeLeft P Q A hA) S ^ 2 +
        departureCount (exchangeRight P Q A hA) S ^ 2

/-- At a pairwise local minimum, all departures of the second layer share one orbit. -/
theorem departures_sameCycle_of_pair_minimal (P Q : Equiv.Perm V) (S : Finset V)
    (hP : departureCount P S = 0) (hmin : PairDepartureMinimal P Q S) :
    ∀ x ∈ departureSet Q S, ∀ y ∈ departureSet Q S,
      (Q⁻¹ * P).SameCycle x y := by
  intro x hx y hy
  by_contra hxy
  let A := cycleSet (Q⁻¹ * P) x
  have hA := cycleSet_invariant P Q x
  have hin : (departureSet Q S ∩ A).Nonempty := by
    refine ⟨x, mem_inter.mpr ⟨hx, ?_⟩⟩
    exact mem_cycleSet.mpr SameCycle.rfl
  have hout : (departureSet Q S \ A).Nonempty := by
    exact ⟨y, mem_sdiff.mpr ⟨hy, fun hyA => hxy (mem_cycleSet.mp hyA)⟩⟩
  have hstrict := (exchange_strictly_balances P Q A S hA hP hin hout).2.2
  exact (Nat.not_lt_of_ge (hmin A hA)) hstrict

#print axioms exchange_arc_count
#print axioms exchange_strictly_balances
#print axioms departures_sameCycle_of_pair_minimal

end

end FractionalCuts
