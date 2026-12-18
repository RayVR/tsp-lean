import CapAlternation

/-!
# Even cycle extensions

One selected vertex is omitted from each odd permutation orbit.
-/

namespace RailBridge

open Finset

theorem even_extension {I : Type} [Fintype I] [DecidableEq I]
    (B : Equiv.Perm I) (W : Finset I)
    (hc : ∀ i, Odd (univ.filter fun j ↦ B.SameCycle i j).card →
      ∃ j ∈ W, B.SameCycle i j) :
    ∃ T : Finset I, Wᶜ ⊆ T ∧
      ∀ i, Even (((univ.filter fun j ↦ B.SameCycle i j) ∩ T).card) := by
  classical
  let orbit := RailBridge.orbit B
  have orbit_eq (i j : I) (hij : B.SameCycle i j) : orbit i = orbit j :=
    orbit_eq_of_sameCycle B hij
  let pick : Finset I → Option I := fun O ↦
    if h : (W ∩ O).Nonempty then some h.choose else none
  have pick_some_mem (O : Finset I) (j : I) (hj : pick O = some j) :
      j ∈ W ∩ O := by
    dsimp [pick] at hj
    split at hj
    next h =>
      simp only [Option.some.injEq] at hj
      subst j
      exact h.choose_spec
    next h => simp at hj
  let T : Finset I := univ.filter fun j ↦
    ¬(Odd (orbit j).card ∧ pick (orbit j) = some j)
  have hWT : Wᶜ ⊆ T := by
    intro j hj
    have hjW : j ∉ W := by simpa using hj
    simp only [T, mem_filter, mem_univ, true_and]
    rintro ⟨_, hpick⟩
    exact hjW (mem_inter.mp (pick_some_mem (orbit j) j hpick)).1
  refine ⟨T, hWT, ?_⟩
  intro i
  let O := orbit i
  by_cases hodd : Odd O.card
  · have hWO : (W ∩ O).Nonempty := by
      obtain ⟨j, hjW, hij⟩ := hc i (by simpa [O, orbit, RailBridge.orbit] using hodd)
      exact ⟨j, mem_inter.mpr ⟨hjW, by simpa [O, orbit, RailBridge.orbit] using hij⟩⟩
    have hpick : ∃ p, pick O = some p := by
      dsimp [pick]
      split
      next h => exact ⟨h.choose, rfl⟩
      next h => exact False.elim (h hWO)
    obtain ⟨p, hpick⟩ := hpick
    have hpO : p ∈ O := (mem_inter.mp (pick_some_mem O p hpick)).2
    have hOT : O ∩ T = O.erase p := by
      ext x
      by_cases hxO : x ∈ O
      · have hix : B.SameCycle i x := by simpa [O, orbit, RailBridge.orbit] using hxO
        have hox : orbit x = O := (orbit_eq i x hix).symm
        simp [T, hxO, hox, hodd, hpick, eq_comm]
      · simp [hxO]
    change Even ((O ∩ T).card)
    rw [hOT, card_erase_of_mem hpO]
    obtain ⟨k, hk⟩ := hodd
    use k
    omega
  · have heven : Even O.card := Nat.not_odd_iff_even.mp hodd
    have hOT : O ∩ T = O := by
      ext x
      by_cases hxO : x ∈ O
      · have hix : B.SameCycle i x := by simpa [O, orbit, RailBridge.orbit] using hxO
        have hox : orbit x = O := (orbit_eq i x hix).symm
        simp [T, hxO, hox, hodd]
      · simp [hxO]
    change Even ((O ∩ T).card)
    rwa [hOT]

#print axioms even_extension

end RailBridge
