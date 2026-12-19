import MixedUnitDegree

/-!
# Cities that belong to no square or triangle

The city sum splits into square cities, triangle cities, and the remaining cities.
-/

namespace SquareAxes

open Finset FractionalCuts
open scoped Classical

noncomputable section

variable {I T V : Type} [Fintype I] [Fintype T]
    [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}

def unitEnds (x : V → V → ℝ) (u : V) : Finset V :=
  univ.filter fun w => 1 ≤ x u w

def UnitEnd (x : V → V → ℝ) (u : V) := {w : V // w ∈ unitEnds x u}

noncomputable instance unitEndFintype (x : V → V → ℝ) (u : V) :
    Fintype (UnitEnd x u) :=
  Fintype.ofFinset (unitEnds x u) (by intro w; rfl)

abbrev Rest (v : I × Bool × Bool → V) (t : T × Fin 3 → V) :=
  {u : V // ¬ (u ∈ Set.range v ∨ u ∈ Set.range t)}

noncomputable instance restFintype : Fintype (Rest v t) := Fintype.ofFinite _

private def mixedCity (v : I × Bool × Bool → V) (t : T × Fin 3 → V) :
    (I × Bool × Bool) ⊕ (T × Fin 3) → V
  | .inl p => v p
  | .inr p => t p

omit [Fintype I] [Fintype T] in
private theorem mixedCity_injective (h : Mixed v t x) :
    Function.Injective (mixedCity v t) := by
  intro p q he
  rcases p with p | p <;> rcases q with q | q
  · exact congrArg Sum.inl (h.injective he)
  · exact (h.apart p q he).elim
  · exact (h.apart q p he.symm).elim
  exact congrArg Sum.inr (h.unique he)

omit [Fintype I] [Fintype T] [Fintype V] [DecidableEq V] in
private theorem mem_range_mixedCity (u : V) :
    u ∈ Set.range (mixedCity v t) ↔ u ∈ Set.range v ∨ u ∈ Set.range t := by
  constructor
  · rintro ⟨p,rfl⟩
    rcases p with p | p
    · exact Or.inl (Set.mem_range_self p)
    exact Or.inr (Set.mem_range_self p)
  rintro (⟨p,rfl⟩ | ⟨p,rfl⟩)
  · exact ⟨.inl p,rfl⟩
  exact ⟨.inr p,rfl⟩

private def restComplEquiv : Rest v t ≃
    {u : V // u ∉ Set.range (mixedCity v t)} where
  toFun u := ⟨u.1,by simpa only [mem_range_mixedCity] using u.2⟩
  invFun u := ⟨u.1,by simpa only [mem_range_mixedCity] using u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def mixedCityEquiv (h : Mixed v t x) :
    ((I × Bool × Bool) ⊕ (T × Fin 3)) ⊕ Rest v t ≃ V :=
  (Equiv.sumCongr (Equiv.ofInjective (mixedCity v t) (mixedCity_injective h))
      restComplEquiv).trans
    (Equiv.sumCompl fun u => u ∈ Set.range (mixedCity v t))

theorem Mixed.sum_cities (h : Mixed v t x) (F : V → ℕ) :
    (∑ u, F u) = (∑ p : I × Bool × Bool, F (v p)) +
      (∑ p : T × Fin 3, F (t p)) + ∑ u : Rest v t, F u.1 := by
  rw [← Equiv.sum_comp (mixedCityEquiv h) F,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  rfl

theorem Mixed.rest_deg (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (u : Rest v t) :
    Fintype.card (UnitEnd x u.1) = 2 := by
  rw [show Fintype.card (UnitEnd x u.1) = (unitEnds x u.1).card from
    Fintype.card_coe (unitEnds x u.1)]
  simpa only [unitEnds,if_neg u.2] using h.unit_degree hn u.1

#print axioms Mixed.sum_cities
#print axioms Mixed.rest_deg

end
end SquareAxes
