import EndpointMass
import PathSubtour

/-!
# Free Endpoint Weights from Component Data

Two endpoint maps `a` and `b` give two different endpoints in each component.
A Boolean map `row` separates the components into two monochrome sets and one mixed set.
Each color gives endpoint sets `D` and `M` and a residual weight `W`.
The sum `y` has unit row sums on endpoints, zero rows outside endpoints, and component cuts of weight `2` or more.
-/

namespace FreeEndpoints

section Definitions

/-- Finite set of all path endpoints. -/
def E {V C : Type*} [DecidableEq V] [Fintype C] (a b : C → V) : Finset V :=
  Finset.univ.image a ∪ Finset.univ.image b

/-- Components in which the two endpoints have color `c`. -/
def mono {V C : Type*} [Fintype C] (a b : C → V) (row : V → Bool) (c : Bool) : Finset C :=
  Finset.univ.filter fun i => row (a i) = c ∧ row (b i) = c

/-- Components in which the two endpoints have different colors. -/
def mixed {V C : Type*} [Fintype C] (a b : C → V) (row : V → Bool) : Finset C :=
  Finset.univ.filter fun i => row (a i) ≠ row (b i)

/-- Endpoints in monochrome components of color `c`. -/
def D {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    (comp : V → C) (a b : C → V) (row : V → Bool) (c : Bool) : Finset V :=
  (E a b).filter fun x => comp x ∈ mono a b row c

/-- Endpoints of color `c` in mixed components. -/
def M {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    (comp : V → C) (a b : C → V) (row : V → Bool) (c : Bool) : Finset V :=
  (E a b).filter fun x => comp x ∈ mixed a b row ∧ row x = c

/-- Residual weight matrix for color `c`. -/
noncomputable def W {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    (comp : V → C) (a b : C → V) (row : V → Bool) (c : Bool) : V → V → ℝ :=
  EndpointMass.w (D comp a b row c) (M comp a b row c) comp
    (mono a b row c).card (mixed a b row).card

/-- Sum of the residual weight matrices for the two colors. -/
noncomputable def y {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    (comp : V → C) (a b : C → V) (row : V → Bool) : V → V → ℝ :=
  W comp a b row false + W comp a b row true

end Definitions

section EndpointFibers

/-- Membership in `E` is the same as `PathSubtour.IsEndpoint`. -/
theorem mem_E_iff {V C : Type*} [DecidableEq V] [Fintype C] (a b : C → V) (x : V) :
    x ∈ E a b ↔ PathSubtour.IsEndpoint a b x := by
  unfold E PathSubtour.IsEndpoint
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

/-- The endpoint `a i` is in `E`. -/
theorem mem_E_a {V C : Type*} [DecidableEq V] [Fintype C] (a b : C → V) (i : C) :
    a i ∈ E a b :=
  (mem_E_iff a b (a i)).mpr ⟨i, Or.inl rfl⟩

/-- The endpoint `b i` is in `E`. -/
theorem mem_E_b {V C : Type*} [DecidableEq V] [Fintype C] (a b : C → V) (i : C) :
    b i ∈ E a b :=
  (mem_E_iff a b (b i)).mpr ⟨i, Or.inr rfl⟩

/-- Each vertex in `E` is `a (comp x)` or `b (comp x)`. -/
theorem eq_a_or_eq_b_of_mem_E {V C : Type*} [DecidableEq V] [Fintype C]
    {comp : V → C} {a b : C → V}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    {x : V} (hx : x ∈ E a b) :
    x = a (comp x) ∨ x = b (comp x) := by
  rcases (mem_E_iff a b x).mp hx with ⟨i, rfl | rfl⟩
  · left
    rw [hcomp_a i]
  · right
    rw [hcomp_b i]

/-- In component `i`, the endpoints are `{a i, b i}`. -/
theorem E_fiber {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    {comp : V → C} {a b : C → V}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (i : C) :
    ((E a b).filter fun x => comp x = i) = {a i, b i} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hcomp⟩
    rcases eq_a_or_eq_b_of_mem_E hcomp_a hcomp_b hx with h | h <;> rw [hcomp] at h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨mem_E_a a b i, hcomp_a i⟩
    · exact ⟨mem_E_b a b i, hcomp_b i⟩

/-- Each component fiber of `E` has `2` elements. -/
theorem card_E_fiber {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    {comp : V → C} {a b : C → V}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (i : C) :
    ((E a b).filter fun x => comp x = i).card = 2 := by
  rw [E_fiber hcomp_a hcomp_b i, Finset.card_pair (hab i)]

/-- Monochrome components of color `c` and mixed components are disjoint. -/
theorem disjoint_mono_mixed {V C : Type*} [Fintype C]
    (a b : C → V) (row : V → Bool) (c : Bool) :
    Disjoint (mono a b row c) (mixed a b row) := by
  rw [Finset.disjoint_left]
  intro i hmono hmix
  have h1 := (Finset.mem_filter.mp hmono).2
  have h2 := (Finset.mem_filter.mp hmix).2
  exact h2 (h1.1.trans h1.2.symm)

/-- Monochrome components of different colors are disjoint. -/
theorem disjoint_mono_false_true {V C : Type*} [Fintype C]
    (a b : C → V) (row : V → Bool) :
    Disjoint (mono a b row false) (mono a b row true) := by
  rw [Finset.disjoint_left]
  intro i hf ht
  have h1 := (Finset.mem_filter.mp hf).2.1
  have h2 := (Finset.mem_filter.mp ht).2.1
  rw [h1] at h2
  exact Bool.false_ne_true h2

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]

/-- The sets `D c` and `M c` are disjoint. -/
theorem disjoint_D_M (comp : V → C) (a b : C → V) (row : V → Bool) (c : Bool) :
    Disjoint (D comp a b row c) (M comp a b row c) := by
  rw [Finset.disjoint_left]
  intro x hD hM
  have hmono : comp x ∈ mono a b row c := (Finset.mem_filter.mp hD).2
  have hmix : comp x ∈ mixed a b row := (Finset.mem_filter.mp hM).2.1
  exact Finset.disjoint_left.mp (disjoint_mono_mixed a b row c) hmono hmix

/-- The union `D c ∪ M c` contains the endpoints of color `c`. -/
theorem mem_D_union_M_iff {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (c : Bool) (x : V) :
    x ∈ D comp a b row c ∪ M comp a b row c ↔ x ∈ E a b ∧ row x = c := by
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with hD | hM
    · rcases Finset.mem_filter.mp hD with ⟨hxE, hmono⟩
      rcases (Finset.mem_filter.mp hmono).2 with ⟨ha, hb⟩
      refine ⟨hxE, ?_⟩
      rcases eq_a_or_eq_b_of_mem_E hcomp_a hcomp_b hxE with h | h <;> rw [h]
      · exact ha
      · exact hb
    · rcases Finset.mem_filter.mp hM with ⟨hxE, _, hrow⟩
      exact ⟨hxE, hrow⟩
  · rintro ⟨hxE, hrow⟩
    by_cases hsame : row (a (comp x)) = row (b (comp x))
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hxE, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rcases eq_a_or_eq_b_of_mem_E hcomp_a hcomp_b hxE with h | h
      · have ha : row (a (comp x)) = c := by rw [← h]; exact hrow
        exact ⟨ha, hsame.symm.trans ha⟩
      · have hb : row (b (comp x)) = c := by rw [← h]; exact hrow
        exact ⟨hsame.trans hb, hb⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr
        ⟨hxE, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩, hrow⟩

/-- The fiber of `D c` for a monochrome component `i` of color `c` is `{a i, b i}`. -/
theorem D_fiber_of_mem {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    {c : Bool} {i : C} (hi : i ∈ mono a b row c) :
    ((D comp a b row c).filter fun x => comp x = i) = {a i, b i} := by
  rw [← E_fiber hcomp_a hcomp_b i]
  ext x
  simp only [D, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hxE, _⟩, hcomp⟩
    exact ⟨hxE, hcomp⟩
  · rintro ⟨hxE, hcomp⟩
    exact ⟨⟨hxE, hcomp.symm ▸ hi⟩, hcomp⟩

/-- The fiber of `D c` for a component not in `mono c` is empty. -/
theorem D_fiber_of_not_mem (comp : V → C) (a b : C → V) (row : V → Bool)
    {c : Bool} {i : C} (hi : i ∉ mono a b row c) :
    ((D comp a b row c).filter fun x => comp x = i) = ∅ := by
  ext x
  simp only [D, Finset.mem_filter, Finset.not_mem_empty, iff_false, not_and]
  rintro ⟨_, hmono⟩ hcomp
  exact hi (hcomp ▸ hmono)

/-- The fiber of `D c` for `i ∈ mono c` has `2` elements. -/
theorem card_D_fiber_of_mem {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    {c : Bool} {i : C} (hi : i ∈ mono a b row c) :
    ((D comp a b row c).filter fun x => comp x = i).card = 2 := by
  rw [D_fiber_of_mem hcomp_a hcomp_b hi, Finset.card_pair (hab i)]

/-- The fiber of `D c` for `i ∉ mono c` has `0` elements. -/
theorem card_D_fiber_of_not_mem (comp : V → C) (a b : C → V) (row : V → Bool)
    {c : Bool} {i : C} (hi : i ∉ mono a b row c) :
    ((D comp a b row c).filter fun x => comp x = i).card = 0 := by
  rw [D_fiber_of_not_mem comp a b row hi, Finset.card_empty]

/-- The fiber of `M c` for a mixed component `i` has one endpoint. -/
theorem M_fiber_of_mem {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (c : Bool) {i : C} (hi : i ∈ mixed a b row) :
    ((M comp a b row c).filter fun x => comp x = i) =
      if row (a i) = c then {a i} else {b i} := by
  have hne : row (a i) ≠ row (b i) := (Finset.mem_filter.mp hi).2
  ext x
  have hmemE : x ∈ E a b ∧ comp x = i ↔ x = a i ∨ x = b i := by
    have h := Finset.ext_iff.mp (E_fiber hcomp_a hcomp_b i) x
    simpa [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using h
  by_cases ha : row (a i) = c
  · have hb : row (b i) ≠ c := by
      intro hb
      exact hne (ha.trans hb.symm)
    rw [if_pos ha]
    simp only [M, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxE, _, hrow⟩, hcomp⟩
      rcases hmemE.mp ⟨hxE, hcomp⟩ with rfl | rfl
      · rfl
      · exact (hb hrow).elim
    · rintro rfl
      exact ⟨⟨mem_E_a a b i, (hcomp_a i).symm ▸ hi, ha⟩, hcomp_a i⟩
  · have hb : row (b i) = c := by
      cases hra : row (a i) <;> cases hrb : row (b i) <;> cases c <;> simp_all
    rw [if_neg ha]
    simp only [M, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxE, _, hrow⟩, hcomp⟩
      rcases hmemE.mp ⟨hxE, hcomp⟩ with rfl | rfl
      · exact (ha hrow).elim
      · rfl
    · rintro rfl
      exact ⟨⟨mem_E_b a b i, (hcomp_b i).symm ▸ hi, hb⟩, hcomp_b i⟩

/-- The fiber of `M c` for a component not in `mixed` is empty. -/
theorem M_fiber_of_not_mem (comp : V → C) (a b : C → V) (row : V → Bool)
    (c : Bool) {i : C} (hi : i ∉ mixed a b row) :
    ((M comp a b row c).filter fun x => comp x = i) = ∅ := by
  ext x
  simp only [M, Finset.mem_filter, Finset.not_mem_empty, iff_false, not_and]
  rintro ⟨_, hmix, _⟩ hcomp
  exact hi (hcomp ▸ hmix)

/-- The fiber of `M c` for `i ∈ mixed` has `1` element. -/
theorem card_M_fiber_of_mem {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (c : Bool) {i : C} (hi : i ∈ mixed a b row) :
    ((M comp a b row c).filter fun x => comp x = i).card = 1 := by
  rw [M_fiber_of_mem hcomp_a hcomp_b c hi]
  split_ifs <;> simp

/-- The fiber of `M c` for `i ∉ mixed` has `0` elements. -/
theorem card_M_fiber_of_not_mem (comp : V → C) (a b : C → V) (row : V → Bool)
    (c : Bool) {i : C} (hi : i ∉ mixed a b row) :
    ((M comp a b row c).filter fun x => comp x = i).card = 0 := by
  rw [M_fiber_of_not_mem comp a b row c hi, Finset.card_empty]

end EndpointFibers

section FiberCounts

/-- Fiber sum for elements with component in `S`. -/
theorem card_filter_comp_mem {V C : Type*} [DecidableEq C]
    (A : Finset V) (S : Finset C) (comp : V → C) :
    (A.filter fun x => comp x ∈ S).card =
      ∑ i ∈ S, (A.filter fun x => comp x = i).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := comp) (t := S)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxA, _⟩, hcomp⟩
      exact ⟨hxA, hcomp⟩
    · rintro ⟨hxA, hcomp⟩
      exact ⟨⟨hxA, hcomp.symm ▸ hi⟩, hcomp⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

/-- The subset of `D c` for `S` has `2 * (S ∩ mono c).card` elements. -/
theorem card_D_filter_comp_mem {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (c : Bool) (S : Finset C) :
    ((D comp a b row c).filter fun x => comp x ∈ S).card =
      2 * (S ∩ mono a b row c).card := by
  rw [card_filter_comp_mem]
  have hterm :
      ∀ i ∈ S,
        ((D comp a b row c).filter fun x => comp x = i).card =
          if i ∈ mono a b row c then 2 else 0 := by
    intro i _
    by_cases hi : i ∈ mono a b row c
    · rw [if_pos hi, card_D_fiber_of_mem hcomp_a hcomp_b hab hi]
    · rw [if_neg hi, card_D_fiber_of_not_mem comp a b row hi]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- The subset of `M c` for `S` has `(S ∩ mixed).card` elements. -/
theorem card_M_filter_comp_mem {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (c : Bool) (S : Finset C) :
    ((M comp a b row c).filter fun x => comp x ∈ S).card =
      (S ∩ mixed a b row).card := by
  rw [card_filter_comp_mem]
  have hterm :
      ∀ i ∈ S,
        ((M comp a b row c).filter fun x => comp x = i).card =
          if i ∈ mixed a b row then 1 else 0 := by
    intro i _
    by_cases hi : i ∈ mixed a b row
    · rw [if_pos hi, card_M_fiber_of_mem hcomp_a hcomp_b c hi]
    · rw [if_neg hi, card_M_fiber_of_not_mem comp a b row c hi]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rfl

/-- The set `D c` has `2 * (mono c).card` elements. -/
theorem card_D {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (c : Bool) :
    (D comp a b row c).card = 2 * (mono a b row c).card := by
  simpa using card_D_filter_comp_mem (row := row) hcomp_a hcomp_b hab c Finset.univ

/-- The set `M c` has `mixed.card` elements. -/
theorem card_M {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (c : Bool) :
    (M comp a b row c).card = (mixed a b row).card := by
  simpa using card_M_filter_comp_mem (row := row) hcomp_a hcomp_b c Finset.univ

/-- Endpoints in `D c` with `f (comp x) = true` have count `2 * ((mono c).filter f).card`. -/
theorem card_D_filter_comp {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (c : Bool) (f : C → Bool) :
    ((D comp a b row c).filter fun x => f (comp x)).card =
      2 * ((mono a b row c).filter fun i => f i).card := by
  have h := card_D_filter_comp_mem (row := row) hcomp_a hcomp_b hab c
    (Finset.univ.filter fun i : C => f i)
  have hlhs :
      ((D comp a b row c).filter fun x => comp x ∈ Finset.univ.filter fun i : C => f i) =
        (D comp a b row c).filter fun x => f (comp x) := by
    ext x
    simp
  have hrhs :
      ((Finset.univ.filter fun i : C => f i) ∩ mono a b row c) =
        (mono a b row c).filter fun i => f i := by
    ext i
    simp [and_comm]
  rw [hlhs, hrhs] at h
  exact h

/-- Endpoints in `M c` with `f (comp x) = true` have count `(mixed.filter f).card`. -/
theorem card_M_filter_comp {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (c : Bool) (f : C → Bool) :
    ((M comp a b row c).filter fun x => f (comp x)).card =
      ((mixed a b row).filter fun i => f i).card := by
  have h := card_M_filter_comp_mem (row := row) hcomp_a hcomp_b c
    (Finset.univ.filter fun i : C => f i)
  have hlhs :
      ((M comp a b row c).filter fun x => comp x ∈ Finset.univ.filter fun i : C => f i) =
        (M comp a b row c).filter fun x => f (comp x) := by
    ext x
    simp
  have hrhs :
      ((Finset.univ.filter fun i : C => f i) ∩ mixed a b row) =
        (mixed a b row).filter fun i => f i := by
    ext i
    simp [and_comm]
  rw [hlhs, hrhs] at h
  exact h

/-- The monochrome sets and the mixed set divide each component set `S`. -/
theorem card_inter_mono_add_mixed {V C : Type*} [Fintype C] [DecidableEq C]
    (a b : C → V) (row : V → Bool) (S : Finset C) :
    (S ∩ mono a b row false).card + (S ∩ mono a b row true).card + (S ∩ mixed a b row).card =
      S.card := by
  have hdisj1 : Disjoint (S ∩ mono a b row false) (S ∩ mono a b row true) :=
    (disjoint_mono_false_true a b row).mono Finset.inter_subset_right Finset.inter_subset_right
  have hdisj2 :
      Disjoint (S ∩ mono a b row false ∪ S ∩ mono a b row true) (S ∩ mixed a b row) := by
    rw [Finset.disjoint_union_left]
    exact ⟨(disjoint_mono_mixed a b row false).mono Finset.inter_subset_right
        Finset.inter_subset_right,
      (disjoint_mono_mixed a b row true).mono Finset.inter_subset_right
        Finset.inter_subset_right⟩
  have hunion :
      (S ∩ mono a b row false ∪ S ∩ mono a b row true) ∪ (S ∩ mixed a b row) = S := by
    ext i
    simp only [Finset.mem_union, Finset.mem_inter, mono, mixed, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    · intro hi
      cases ha : row (a i) <;> cases hb : row (b i)
      · exact Or.inl (Or.inl ⟨hi, rfl, rfl⟩)
      · exact Or.inr ⟨hi, by decide⟩
      · exact Or.inr ⟨hi, by decide⟩
      · exact Or.inl (Or.inr ⟨hi, rfl, rfl⟩)
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]

/-- The component counts have sum `Fintype.card C`. -/
theorem card_mono_add_mixed {V C : Type*} [Fintype C] [DecidableEq C]
    (a b : C → V) (row : V → Bool) :
    (mono a b row false).card + (mono a b row true).card + (mixed a b row).card =
      Fintype.card C := by
  simpa using card_inter_mono_add_mixed a b row Finset.univ

/-- The counts on components with `f i = true` have sum `(Finset.univ.filter f).card`. -/
theorem card_filter_mono_add_mixed {V C : Type*} [Fintype C] [DecidableEq C]
    (a b : C → V) (row : V → Bool) (f : C → Bool) :
    ((mono a b row false).filter fun i => f i).card +
      ((mono a b row true).filter fun i => f i).card +
      ((mixed a b row).filter fun i => f i).card =
      (Finset.univ.filter fun i : C => f i).card := by
  have h := card_inter_mono_add_mixed a b row (Finset.univ.filter fun i : C => f i)
  have h1 :
      ((Finset.univ.filter fun i : C => f i) ∩ mono a b row false) =
        (mono a b row false).filter fun i => f i := by
    ext i
    simp [and_comm]
  have h2 :
      ((Finset.univ.filter fun i : C => f i) ∩ mono a b row true) =
        (mono a b row true).filter fun i => f i := by
    ext i
    simp [and_comm]
  have h3 :
      ((Finset.univ.filter fun i : C => f i) ∩ mixed a b row) =
        (mixed a b row).filter fun i => f i := by
    ext i
    simp [and_comm]
  rw [h1, h2, h3] at h
  exact h

/-- If `3 ≤ mixed.card`, then `3 ≤ Fintype.card C`. -/
theorem three_le_card_C {V C : Type*} [Fintype C] [DecidableEq C]
    {a b : C → V} {row : V → Bool}
    (hmixed : 3 ≤ (mixed a b row).card) :
    3 ≤ Fintype.card C := by
  have h := card_mono_add_mixed a b row
  omega

end FiberCounts

section WeightProperties

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]

private theorem forest_a_le_one (p r : ℕ) (hr : 3 ≤ r) :
    ForestMoments.a p r ≤ 1 := by
  unfold ForestMoments.a
  have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hr' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : (1 : ℝ) ≤ 2 * (p : ℝ) + (r : ℝ) - 2 := by linarith
  exact (div_le_one (by linarith)).mpr hden

private theorem forest_b_le_one (p r : ℕ) (hr : 3 ≤ r) :
    ForestMoments.b p r ≤ 1 := by
  unfold ForestMoments.b
  have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hr' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < 2 * (p : ℝ) + (r : ℝ) - 2 := by linarith
  have hle : (r : ℝ) - 2 ≤ ((r : ℝ) - 1) * (2 * (p : ℝ) + (r : ℝ) - 2) := by
    nlinarith
  exact (div_le_one (mul_pos h1 h2)).mpr hle

/-- The color weight `W c` is symmetric. -/
theorem W_symm (comp : V → C) (a b : C → V) (row : V → Bool) (c : Bool) (u v : V) :
    W comp a b row c u v = W comp a b row c v u :=
  EndpointMass.w_symm _ _ comp _ _ u v

/-- The color weight `W c` is nonnegative when `3 ≤ mixed.card`. -/
theorem W_nonneg {comp : V → C} {a b : C → V} {row : V → Bool}
    (hmixed : 3 ≤ (mixed a b row).card) (c : Bool) (u v : V) :
    0 ≤ W comp a b row c u v :=
  EndpointMass.w_nonneg _ _ comp _ _ hmixed u v

/-- The color weight `W c` is zero on the diagonal. -/
theorem W_diag (comp : V → C) (a b : C → V) (row : V → Bool) (c : Bool) (u : V) :
    W comp a b row c u u = 0 :=
  EndpointMass.w_diag _ _ comp _ _ u

/-- The color weight `W c` is zero when two vertices are in the same component. -/
theorem W_eq_zero_of_comp_eq (comp : V → C) (a b : C → V) (row : V → Bool) (c : Bool)
    {u v : V} (hcomp : comp u = comp v) :
    W comp a b row c u v = 0 :=
  EndpointMass.w_eq_zero_of_comp_eq _ _ comp _ _ hcomp

/-- The color weight `W c` is zero when the first vertex is not in `E`. -/
theorem W_eq_zero_of_not_mem_left (comp : V → C) (a b : C → V) (row : V → Bool) (c : Bool)
    {u v : V} (hu : u ∉ E a b) :
    W comp a b row c u v = 0 := by
  apply EndpointMass.w_eq_zero_of_not_mem_left
  intro hmem
  rcases Finset.mem_union.mp hmem with hD | hM
  · exact hu (Finset.mem_filter.mp hD).1
  · exact hu (Finset.mem_filter.mp hM).1

/-- The color weight `W c` is zero when the second vertex is not in `E`. -/
theorem W_eq_zero_of_not_mem_right (comp : V → C) (a b : C → V) (row : V → Bool) (c : Bool)
    {u v : V} (hv : v ∉ E a b) :
    W comp a b row c u v = 0 := by
  rw [W_symm]
  exact W_eq_zero_of_not_mem_left comp a b row c hv

/-- The color weight `W c` is zero when `row u ≠ c`. -/
theorem W_eq_zero_of_row_ne_left {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    {c : Bool} {u v : V} (hrow : row u ≠ c) :
    W comp a b row c u v = 0 := by
  apply EndpointMass.w_eq_zero_of_not_mem_left
  intro hmem
  exact hrow ((mem_D_union_M_iff hcomp_a hcomp_b c u).mp hmem).2

/-- The color weight `W c` is zero when `row v ≠ c`. -/
theorem W_eq_zero_of_row_ne_right {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    {c : Bool} {u v : V} (hrow : row v ≠ c) :
    W comp a b row c u v = 0 := by
  rw [W_symm]
  exact W_eq_zero_of_row_ne_left hcomp_a hcomp_b hrow

/-- Each value of `W c` is `1` or less when `3 ≤ mixed.card`. -/
theorem W_le_one {comp : V → C} {a b : C → V} {row : V → Bool}
    (hmixed : 3 ≤ (mixed a b row).card) (c : Bool) (u v : V) :
    W comp a b row c u v ≤ 1 := by
  unfold W EndpointMass.w
  split_ifs
  · exact zero_le_one
  · exact forest_b_le_one _ _ hmixed
  · exact forest_a_le_one _ _ hmixed

/-- The weight `y` is symmetric. -/
theorem y_symm (comp : V → C) (a b : C → V) (row : V → Bool) (u v : V) :
    y comp a b row u v = y comp a b row v u := by
  simp only [y, Pi.add_apply]
  rw [W_symm comp a b row false u v, W_symm comp a b row true u v]

/-- The weight `y` is nonnegative when `3 ≤ mixed.card`. -/
theorem y_nonneg {comp : V → C} {a b : C → V} {row : V → Bool}
    (hmixed : 3 ≤ (mixed a b row).card) (u v : V) :
    0 ≤ y comp a b row u v := by
  simp only [y, Pi.add_apply]
  exact add_nonneg (W_nonneg hmixed false u v) (W_nonneg hmixed true u v)

/-- The weight `y` is zero on the diagonal. -/
theorem y_diag (comp : V → C) (a b : C → V) (row : V → Bool) (u : V) :
    y comp a b row u u = 0 := by
  simp only [y, Pi.add_apply, W_diag, add_zero]

/-- The weight `y` is zero when two vertices are in the same component. -/
theorem y_eq_zero_of_comp_eq (comp : V → C) (a b : C → V) (row : V → Bool)
    {u v : V} (hcomp : comp u = comp v) :
    y comp a b row u v = 0 := by
  simp only [y, Pi.add_apply, W_eq_zero_of_comp_eq comp a b row _ hcomp, add_zero]

/-- The weight `y` is zero when the first vertex is not in `E`. -/
theorem y_eq_zero_of_not_mem_left (comp : V → C) (a b : C → V) (row : V → Bool)
    {u v : V} (hu : u ∉ E a b) :
    y comp a b row u v = 0 := by
  simp only [y, Pi.add_apply, W_eq_zero_of_not_mem_left comp a b row _ hu, add_zero]

/-- The weight `y` is zero when the second vertex is not in `E`. -/
theorem y_eq_zero_of_not_mem_right (comp : V → C) (a b : C → V) (row : V → Bool)
    {u v : V} (hv : v ∉ E a b) :
    y comp a b row u v = 0 := by
  rw [y_symm]
  exact y_eq_zero_of_not_mem_left comp a b row hv

/-- If `y u v ≠ 0`, then `u` is an endpoint. -/
theorem y_supp (comp : V → C) (a b : C → V) (row : V → Bool)
    {u v : V} (hy : y comp a b row u v ≠ 0) :
    PathSubtour.IsEndpoint a b u := by
  rw [← mem_E_iff]
  by_contra hu
  exact hy (y_eq_zero_of_not_mem_left comp a b row hu)

/-- Each value of `y` is `1` or less when `3 ≤ mixed.card`. -/
theorem y_le_one {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hmixed : 3 ≤ (mixed a b row).card) (u v : V) :
    y comp a b row u v ≤ 1 := by
  simp only [y, Pi.add_apply]
  cases hrow : row u
  · have htrue : W comp a b row true u v = 0 :=
      W_eq_zero_of_row_ne_left hcomp_a hcomp_b (by rw [hrow]; decide)
    rw [htrue, add_zero]
    exact W_le_one hmixed false u v
  · have hfalse : W comp a b row false u v = 0 :=
      W_eq_zero_of_row_ne_left hcomp_a hcomp_b (by rw [hrow]; decide)
    rw [hfalse, zero_add]
    exact W_le_one hmixed true u v

end WeightProperties

section LocalRowSums

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- Each endpoint of color `c` has row sum `1` for `W c`. -/
theorem W_rowSum_eq_one {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (hmixed : 3 ≤ (mixed a b row).card)
    {c : Bool} {u : V} (huE : u ∈ E a b) (hrow : row u = c) :
    ∑ v : V, W comp a b row c u v = 1 := by
  have hu : u ∈ D comp a b row c ∪ M comp a b row c :=
    (mem_D_union_M_iff hcomp_a hcomp_b c u).mpr ⟨huE, hrow⟩
  refine EndpointMass.rowSum_eq_one hmixed (disjoint_D_M comp a b row c)
    (card_D hcomp_a hcomp_b hab c) (card_M hcomp_a hcomp_b c) ?_ ?_ ?_ ?_ hu
  · intro x hx
    exact card_D_fiber_of_mem hcomp_a hcomp_b hab (Finset.mem_filter.mp hx).2
  · intro x hx
    have hnot : comp x ∉ mixed a b row :=
      Finset.disjoint_left.mp (disjoint_mono_mixed a b row c) (Finset.mem_filter.mp hx).2
    exact card_M_fiber_of_not_mem comp a b row c hnot
  · intro x hx
    exact card_M_fiber_of_mem hcomp_a hcomp_b c (Finset.mem_filter.mp hx).2.1
  · intro x hx
    have hnot : comp x ∉ mono a b row c :=
      Finset.disjoint_right.mp (disjoint_mono_mixed a b row c) (Finset.mem_filter.mp hx).2.1
    exact card_D_fiber_of_not_mem comp a b row hnot

/-- Vertices not in `E` have row sum `0` for `W c`. -/
theorem W_rowSum_eq_zero_of_not_mem (comp : V → C) (a b : C → V) (row : V → Bool)
    (c : Bool) {u : V} (hu : u ∉ E a b) :
    ∑ v : V, W comp a b row c u v = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  exact W_eq_zero_of_not_mem_left comp a b row c hu

/-- Vertices with `row u ≠ c` have row sum `0` for `W c`. -/
theorem W_rowSum_eq_zero_of_row_ne {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    {c : Bool} {u : V} (hrow : row u ≠ c) :
    ∑ v : V, W comp a b row c u v = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  exact W_eq_zero_of_row_ne_left hcomp_a hcomp_b hrow

/-- Each endpoint in `E` has row sum `1` for `y`. -/
theorem y_rowSum_eq_one {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (hmixed : 3 ≤ (mixed a b row).card)
    {u : V} (hu : u ∈ E a b) :
    ∑ v : V, y comp a b row u v = 1 := by
  simp only [y, Pi.add_apply, Finset.sum_add_distrib]
  cases hrow : row u
  · rw [W_rowSum_eq_one hcomp_a hcomp_b hab hmixed hu hrow,
      W_rowSum_eq_zero_of_row_ne hcomp_a hcomp_b (by rw [hrow]; decide), add_zero]
  · rw [W_rowSum_eq_zero_of_row_ne hcomp_a hcomp_b (by rw [hrow]; decide),
      W_rowSum_eq_one hcomp_a hcomp_b hab hmixed hu hrow, zero_add]

/-- Each endpoint `a i` has row sum `1` for `y`. -/
theorem y_rowSum_eq_one_a {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (hmixed : 3 ≤ (mixed a b row).card)
    (i : C) :
    ∑ v : V, y comp a b row (a i) v = 1 :=
  y_rowSum_eq_one hcomp_a hcomp_b hab hmixed (mem_E_a a b i)

/-- Each endpoint `b i` has row sum `1` for `y`. -/
theorem y_rowSum_eq_one_b {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (hmixed : 3 ≤ (mixed a b row).card)
    (i : C) :
    ∑ v : V, y comp a b row (b i) v = 1 :=
  y_rowSum_eq_one hcomp_a hcomp_b hab hmixed (mem_E_b a b i)

/-- Vertices not in `E` have row sum `0` for `y`. -/
theorem y_rowSum_eq_zero (comp : V → C) (a b : C → V) (row : V → Bool)
    {u : V} (hu : u ∉ E a b) :
    ∑ v : V, y comp a b row u v = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  exact y_eq_zero_of_not_mem_left comp a b row hu

end LocalRowSums

section ComponentCuts

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- The component cut weight of `W c` is equal to `ForestMoments.red` for `f`. -/
theorem W_cut_eq_red {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (c : Bool) (f : C → Bool) :
    PathSubtour.cut (W comp a b row c) (f ∘ comp) =
      ForestMoments.red (mono a b row c).card (mixed a b row).card
        ((mono a b row c).filter fun i => f i).card
        ((mixed a b row).filter fun i => f i).card :=
  EndpointMass.cut_eq_red (disjoint_D_M comp a b row c)
    (card_D hcomp_a hcomp_b hab c) (card_M hcomp_a hcomp_b c) f
    (card_D_filter_comp hcomp_a hcomp_b hab c f)
    (card_M_filter_comp hcomp_a hcomp_b c f)

/-- The component cut weight of `y` is equal to the sum of the two color cut weights. -/
theorem y_cut_eq_red_add {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (f : C → Bool) :
    PathSubtour.cut (y comp a b row) (f ∘ comp) =
      ForestMoments.red (mono a b row false).card (mixed a b row).card
        ((mono a b row false).filter fun i => f i).card
        ((mixed a b row).filter fun i => f i).card +
      ForestMoments.red (mono a b row true).card (mixed a b row).card
        ((mono a b row true).filter fun i => f i).card
        ((mixed a b row).filter fun i => f i).card := by
  unfold y
  rw [PathSubtour.cut_add, W_cut_eq_red hcomp_a hcomp_b hab false f,
    W_cut_eq_red hcomp_a hcomp_b hab true f]

/-- Each nonconstant component cut of `y` has weight `2` or more. -/
theorem two_le_cut_comp {comp : V → C} {a b : C → V} {row : V → Bool}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    (hab : ∀ i : C, a i ≠ b i)
    (hmixed : 3 ≤ (mixed a b row).card)
    {f : C → Bool} (hf : PathSubtour.Nonconstant f) :
    2 ≤ PathSubtour.cut (y comp a b row) (f ∘ comp) := by
  have hpos : 0 < (Finset.univ.filter fun i : C => f i).card := by
    rcases hf with ⟨u, v, huv⟩
    cases hfu : f u
    · have hfv : f v = true := by
        cases hfv' : f v
        · exact (huv (hfu.trans hfv'.symm)).elim
        · rfl
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfv⟩⟩
    · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩⟩
  have hlt : (Finset.univ.filter fun i : C => f i).card < Fintype.card C := by
    rcases hf with ⟨u, v, huv⟩
    have hex_false : ∃ k : C, f k = false := by
      cases hfu : f u
      · exact ⟨u, hfu⟩
      · cases hfv : f v
        · exact ⟨v, hfv⟩
        · exact (huv (hfu.trans hfv.symm)).elim
    rcases hex_false with ⟨k, hk⟩
    have hssub : (Finset.univ.filter fun i : C => f i) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hmem : k ∈ Finset.univ.filter fun i : C => f i := by
        rw [heq]
        exact Finset.mem_univ k
      have htrue : f k = true := (Finset.mem_filter.mp hmem).2
      rw [hk] at htrue
      exact Bool.false_ne_true htrue
    simpa [Finset.card_univ] using Finset.card_lt_card hssub
  have hsum_sel := card_filter_mono_add_mixed a b row f
  have hsum_all := card_mono_add_mixed a b row
  have hne :
      0 < ((mono a b row false).filter fun i => f i).card +
        ((mono a b row true).filter fun i => f i).card +
        ((mixed a b row).filter fun i => f i).card := by
    omega
  have hproper :
      ((mono a b row false).filter fun i => f i).card +
        ((mono a b row true).filter fun i => f i).card +
        ((mixed a b row).filter fun i => f i).card <
      (mono a b row false).card + (mono a b row true).card + (mixed a b row).card := by
    omega
  exact EndpointMass.two_le_cut_add hmixed
    (disjoint_D_M comp a b row false) (disjoint_D_M comp a b row true)
    (card_D hcomp_a hcomp_b hab false) (card_M hcomp_a hcomp_b false)
    (card_D hcomp_a hcomp_b hab true) (card_M hcomp_a hcomp_b true)
    f
    (card_D_filter_comp hcomp_a hcomp_b hab false f)
    (card_M_filter_comp hcomp_a hcomp_b false f)
    (card_D_filter_comp hcomp_a hcomp_b hab true f)
    (card_M_filter_comp hcomp_a hcomp_b true f)
    hne hproper

end ComponentCuts

#print axioms E_fiber
#print axioms card_D_filter_comp_mem
#print axioms card_M_filter_comp_mem
#print axioms card_D
#print axioms card_M
#print axioms three_le_card_C
#print axioms W_le_one
#print axioms y_symm
#print axioms y_nonneg
#print axioms y_diag
#print axioms y_eq_zero_of_not_mem_left
#print axioms y_eq_zero_of_not_mem_right
#print axioms y_supp
#print axioms y_le_one
#print axioms W_rowSum_eq_one
#print axioms y_rowSum_eq_one
#print axioms y_rowSum_eq_one_a
#print axioms y_rowSum_eq_one_b
#print axioms y_rowSum_eq_zero
#print axioms W_cut_eq_red
#print axioms y_cut_eq_red_add
#print axioms two_le_cut_comp

end FreeEndpoints
