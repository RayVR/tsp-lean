import SelectedCutTours
namespace UltrametricOutsideCut
open TSPRealTours SelectedCutTours
variable {V : Type*}

def StrongTriangle (U : V → V → ℝ) : Prop :=
  ∀ x y z, U x z ≤ max (U x y) (U y z)

theorem outer_ultrametric_bound (U : V → V → ℝ)
    (hu : StrongTriangle U) (symm : ∀ i j, U i j = U j i)
    (i j k l : V) (hin : U j l ≤ max (U i j) (U k l)) :
    U i k ≤ max (U i j) (U k l) := by
  have h₁ := hu j l k
  rw [symm l k] at h₁
  have h₂ := h₁.trans <| max_le hin (le_max_right _ _)
  exact (hu i j k).trans (max_le (le_max_left _ _) h₂)

theorem pointwise_exchange (c U : V → V → ℝ) (hu : StrongTriangle U)
    (symm : ∀ i j, U i j = U j i) (i j k l : V)
    (hin : U j l ≤ max (U i j) (U k l))
    (hc₁ : U i j ≤ c i j) (hc₂ : U k l ≤ c k l)
    (margin : c i k - U i k < min (U i j) (U k l) - c j l) :
    c i k + c j l < c i j + c k l := by
  have hb := outer_ultrametric_bound U hu symm i j k l hin
  have hd := min_add_max (U i j) (U k l)
  linarith only [hb,hd,hc₁,hc₂,margin]

/-- The cut side is true. A symmetric lower ultrametric with the local
outside-residual margin forces two crossings in every optimum. No residual
cap inside or across the cut and no metric assumption on c are used. -/
theorem every_optimum_crosses_twice (c U : V → V → ℝ)
    (hc : ∀ i j, c i j = c j i) (hu : StrongTriangle U)
    (hus : ∀ i j, U i j = U j i) (lower : ∀ i j, U i j ≤ c i j)
    (s : V → Bool) (r : V) (tour : List V) (ht : IsTour r tour)
    (hr : s r = false) (hne : ∃ v, s v = true)
    (h A B : ℝ) (margin : A+B < h)
    (upperInsideU : ∀ i j, s i = true → s j = true → U i j ≤ h)
    (lowerAcross : ∀ i j, s i = false → s j = true → h ≤ U i j)
    (upperInsideC : ∀ i j, s i = true → s j = true → i ≠ j → c i j ≤ A)
    (upperOutsideResidual :
      ∀ i j, s i = false → s j = false → i ≠ j → c i j-U i j ≤ B)
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    crossing s r tour r = 2 := by
  refine exactly_two c hc s r tour ht hr hne ?_ opt
  intro i j k l hi hk hj hl hik hjl
  have h₁ := lowerAcross i j hi hj
  have h₂ := lowerAcross k l hk hl
  have hiU : U j l ≤ max (U i j) (U k l) :=
    (upperInsideU j l hj hl).trans (h₁.trans (le_max_left _ _))
  apply pointwise_exchange c U hu hus i j k l hiU (lower i j) (lower k l)
  have hm : h ≤ min (U i j) (U k l) := le_min h₁ h₂
  linarith only [hm,margin,upperInsideC j l hj hl hjl,
    upperOutsideResidual i k hi hk hik]

/-- The cost bounds apply only to pairs of clean vertices.
The ultrametric can differ arbitrarily from the costs at dirty vertices. -/
theorem every_optimum_crossing_bound (c U : V → V → ℝ)
    (hc : ∀ i j, c i j = c j i) (hu : StrongTriangle U)
    (hus : ∀ i j, U i j = U j i)
    (s : V → Bool) (r : V) (tour : List V) (ht : IsTour r tour)
    (D : Finset V) (h A B : ℝ) (margin : A + B < h)
    (inside : ∀ i j, s i = true → s j = true → i ∉ D → j ∉ D → i ≠ j →
      U i j ≤ h ∧ c i j ≤ A)
    (across : ∀ i j, s i = false → s j = true → i ∉ D → j ∉ D →
      h ≤ U i j ∧ U i j ≤ c i j)
    (outside : ∀ i j, s i = false → s j = false → i ∉ D → j ∉ D → i ≠ j →
      c i j - U i j ≤ B)
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    crossing s r tour r ≤ 2 * D.card + 2 := by
  refine crossing_bound c hc s r tour ht D ?_ opt
  intro i j k l hi hk hj hl di dj dk dl hik hjl
  obtain ⟨h₁,lo₁⟩ := across i j hi hj di dj
  obtain ⟨h₂,lo₂⟩ := across k l hk hl dk dl
  obtain ⟨hin,upper⟩ := inside j l hj hl dj dl hjl
  refine pointwise_exchange c U hu hus i j k l
    (hin.trans (h₁.trans (le_max_left _ _))) lo₁ lo₂ ?_
  linarith only [le_min h₁ h₂, margin, upper, outside i k hi hk di dk hik]

theorem singleton_side_optimum (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i)
    (s : V → Bool) (r : V) (tour : List V) (ht : IsTour r tour)
    (hr : s r = false) (hne : ∃ v, s v = true)
    (single : (∀ i j, s i = false → s j = false → i = j) ∨
      (∀ i j, s i = true → s j = true → i = j))
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    crossing s r tour r = 2 := by
  refine exactly_two c hc s r tour ht hr hne ?_ opt
  intro i j k l hi hk hj hl hik hjl
  rcases single with h | h
  · exact (hik (h i k hi hk)).elim
  · exact (hjl (h j l hj hl)).elim

#print axioms outer_ultrametric_bound
#print axioms pointwise_exchange
#print axioms every_optimum_crosses_twice
#print axioms every_optimum_crossing_bound
#print axioms singleton_side_optimum
end UltrametricOutsideCut
