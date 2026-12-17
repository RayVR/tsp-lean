import DirectedProjection
import CutObjectives

/-!
A graph metric charges one more unit when a tour uses a missing edge.
-/

namespace GraphTours

open SelectedCutTours TSPRealTours

/-- Graph edges cost one, and missing edges cost two. -/
def edgePrice {J : Type} [DecidableEq J] (g : J → J → Bool) (u v : J) : ℝ :=
  if u = v then 0 else if g u v then 1 else 2

/-- A symmetric graph gives a metric with costs one and two. -/
theorem edgePrice_metric {J : Type} [DecidableEq J] (g : J → J → Bool)
    (hs : ∀ a b, g a b = g b a) :
    (∀ v : J, edgePrice g v v = 0) ∧
      (∀ a b : J, a ≠ b → 0 < edgePrice g a b) ∧
      (∀ a b : J, edgePrice g a b = edgePrice g b a) ∧
      ∀ a b c : J, edgePrice g a c ≤ edgePrice g a b + edgePrice g b c := by
  refine ⟨fun v => by simp [edgePrice], ?_, ?_, ?_⟩
  · intro a b hab
    simp only [edgePrice, if_neg hab]
    split <;> norm_num
  · intro a b
    by_cases hab : a = b
    · subst b
      rfl
    · simp [edgePrice, hab, Ne.symm hab, hs]
  · intro a b c
    by_cases hab : a = b
    · subst b
      simp [edgePrice]
    by_cases hbc : b = c
    · subst c
      simp [edgePrice]
    by_cases hac : a = c
    · subst c
      rw [show edgePrice g a a = 0 by simp [edgePrice]]
      have hleft : 0 ≤ edgePrice g a b := by
        simp only [edgePrice, if_neg hab]
        split <;> norm_num
      have hright : 0 ≤ edgePrice g b a := by
        simp only [edgePrice, if_neg (Ne.symm hab)]
        split <;> norm_num
      exact add_nonneg hleft hright
    simp only [edgePrice, if_neg hab, if_neg hbc, if_neg hac]
    cases g a c <;> cases g a b <;> cases g b c <;> norm_num

private theorem list_sum_ge_length {A : Type} (xs : List A) (c : A → ℝ)
    (h1 : ∀ e ∈ xs, 1 ≤ c e) :
    (xs.length : ℝ) ≤ (xs.map c).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one,
      List.map_cons, List.sum_cons]
    have he := h1 e (by simp)
    have htail := ih (fun z hz => h1 z (List.mem_cons_of_mem e hz))
    linarith

private theorem list_sum_ge_length_add_one {A : Type} (xs : List A) (c : A → ℝ)
    (h1 : ∀ e ∈ xs, 1 ≤ c e) {e₀ : A} (he₀ : e₀ ∈ xs) (h2 : 2 ≤ c e₀) :
    (xs.length : ℝ) + 1 ≤ (xs.map c).sum := by
  induction xs with
  | nil => simp at he₀
  | cons e xs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one,
      List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp he₀ with rfl | he₀
    · have hrest : (xs.length : ℝ) ≤ (xs.map c).sum :=
        list_sum_ge_length xs c (fun z hz => h1 z (List.mem_cons_of_mem e₀ hz))
      linarith
    · have he := h1 e (by simp)
      have htail := ih (fun z hz => h1 z (List.mem_cons_of_mem e hz)) he₀
      linarith

/-- Each lifted tour pays one more unit for a missing graph edge. -/
theorem valid {J V : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
    {g : J → J → Bool} (hs : ∀ a b, g a b = g b a)
    (hn : ∀ r l, IsTour r l → ∃ e ∈ arcs r l r, g e.1 e.2 = false)
    {f : V → J} (hf : Function.Surjective f) {r : V} {l : List V}
    (ht : IsTour r l) :
    (Fintype.card J : ℝ) + 1 ≤
      pathCost (fun u v => edgePrice g (f u) (f v)) r l r := by
  obtain ⟨q, hq, hshortcut⟩ := DirectedProjection.exists_shortcut_tour f hf
    (edgePrice g) (edgePrice_metric g hs).2.2.2 ht
  obtain ⟨e, he, hmissing⟩ := hn (f r) q hq
  have hcard : 2 ≤ Fintype.card J := Fintype.one_lt_card
  have hone : ∀ d ∈ arcs (f r) q (f r), 1 ≤ edgePrice g d.1 d.2 := by
    intro d hd
    have hne := RankObstruction.arc_ne_of_tour hq hcard hd
    simp only [edgePrice, if_neg hne]
    split <;> norm_num
  have htwo : 2 ≤ edgePrice g e.1 e.2 := by
    have hne := RankObstruction.arc_ne_of_tour hq hcard he
    simp [edgePrice, hne, hmissing]
  have hsum := list_sum_ge_length_add_one (arcs (f r) q (f r))
    (fun d => edgePrice g d.1 d.2) hone he htwo
  have hlength : (arcs (f r) q (f r)).length = Fintype.card J := by
    rw [RankObstruction.arcs_length, RankObstruction.tour_length_eq_card hq]
  rw [hlength, ← RankObstruction.pathCost_eq_sum_arcs] at hsum
  exact hsum.trans hshortcut

#print axioms edgePrice_metric
#print axioms valid

end GraphTours
