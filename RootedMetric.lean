import TightEdges
import ShoreTour

/-!
# Metric tours from a rooted terminal graph

A `Terminal` graph on all vertices other than the root gives a metric tour bound.
The cost of the four root edges decreases this bound.
-/

namespace CutParityLaw

open Finset RailBridge TSPRealTours FractionalCuts

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype E]

/-- A `Terminal` graph on the complement of one root gives the metric tour bound. -/
theorem terminal_rooted_four_thirds (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (o : V)
    (h : ∃ p : Fin 4 ≃ ↥(rim g (univ.erase o)),
      Terminal (core g (univ.erase o)) (near g (univ.erase o) ∘ p))
    (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3) * objective c (graphPoint 4 g) -
        (1 / 6) * ∑ e, if (g e).1 = o ∨ (g e).2 = o
          then c (g e).1 (g e).2 else 0 := by
  classical
  let S := univ.erase o
  obtain ⟨p, hp⟩ := h
  let b : Option ↥S → V
    | none => o
    | some v => v.1
  have hb : Function.Surjective b := by
    intro v
    by_cases hv : v = o
    · exact ⟨none, hv.symm⟩
    · exact ⟨some ⟨v, by simp [S, hv]⟩, rfl⟩
  obtain ⟨l, hlTour, hcost⟩ := hp.four_thirds b hb r c hsym hz ht
  refine ⟨l, hlTour, hcost.trans_eq ?_⟩
  let w (e : E) := c (g e).1 (g e).2
  have hbody_rim : body g S ∪ rim g S = univ := by
    ext e
    by_cases h₁ : (g e).1 = o <;> by_cases h₂ : (g e).2 = o
    · exact (hl e (h₁.trans h₂.symm)).elim
    · simp [body, rim, S, h₁, h₂]
    · simp [body, rim, S, h₁, h₂]
    · simp [body, rim, S, h₁, h₂]
  have hdisj : Disjoint (body g S) (rim g S) := by
    apply disjoint_left.mpr
    intro e heBody heRim
    exact (mem_rim _).mp heRim (iff_of_true ((mem_body _).mp heBody).1
      ((mem_body _).mp heBody).2)
  have hsum : (∑ e : ↥(body g S), w e) + (∑ e : ↥(rim g S), w e) = ∑ e, w e := by
    rw [← sum_subtype (body g S) (fun _ => Iff.rfl),
      ← sum_subtype (rim g S) (fun _ => Iff.rfl), ← sum_union hdisj, hbody_rim]
  have hnear (e : ↥(rim g S)) :
      c (b (some (near g S e))) (b none) = w e := by
    change c (near g S e).val o = c (g e).1 (g e).2
    by_cases he : (g e).1 ∈ S
    · rw [show (near g S e).val = (g e).1 from near_left e he]
      have hroot : (g e).2 = o := by
        have hn := (mem_rim _).mp e.property
        have hout : (g e).2 ∉ S := fun hin => hn (iff_of_true he hin)
        simpa [S] using hout
      rw [hroot]
    · have hin : (g e).2 ∈ S := by
        have hn := (mem_rim _).mp e.property
        by_cases hout : (g e).2 ∈ S
        · exact hout
        · exact (hn (iff_of_false he hout)).elim
      rw [show (near g S e).val = (g e).2 from near_right e hin]
      have hroot : (g e).1 = o := by simpa [S] using he
      rw [hroot, hsym]
  have hrim : (∑ j, c (b (some ((near g S ∘ p) j))) (b none)) =
      ∑ e : ↥(rim g S), w e := by
    change (∑ j, c (near g S (p j)).val o) = _
    calc
      (∑ j, c (near g S (p j)).val o) =
          ∑ e : ↥(rim g S), c (near g S e).val o :=
        Equiv.sum_comp p (fun e => c (near g S e).val o)
      _ = _ := by
        apply sum_congr rfl
        intro e _
        exact hnear e
  have hroot_sum : (∑ e : ↥(rim g S), w e) =
      ∑ e, if (g e).1 = o ∨ (g e).2 = o then w e else 0 := by
    rw [← sum_subtype (rim g S) (fun _ => Iff.rfl), ← sum_filter]
    congr 1
    ext e
    by_cases h₁ : (g e).1 = o <;> by_cases h₂ : (g e).2 = o
    · exact (hl e (h₁.trans h₂.symm)).elim
    · simp [mem_rim, S, h₁, h₂]
    · simp [mem_rim, S, h₁, h₂]
    · simp [mem_rim, S, h₁, h₂]
  have hlift :
      (∑ d, c
        (b (close (core g S) (near g S ∘ p) d).1)
        (b (close (core g S) (near g S ∘ p) d).2)) = ∑ e, w e := by
    rw [Fintype.sum_sum_type]
    change (∑ e : ↥(body g S), c (g e).1 (g e).2) +
      ∑ j, c (b (some ((near g S ∘ p) j))) (b none) = _
    rw [hrim]
    exact hsum
  rw [graphPoint_cost 4 _ c hsym, graphPoint_cost 4 g c hsym, hlift, hrim, hroot_sum]

/-- Each ordered shore gets the same tour bound from `terminal_rooted_four_thirds`. -/
theorem OrderedShore.rooted_four_thirds (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (o : V)
    (h : OrderedShore g (univ.erase o)) (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3) * objective c (graphPoint 4 g) -
        (1 / 6) * ∑ e, if (g e).1 = o ∨ (g e).2 = o
          then c (g e).1 (g e).2 else 0 :=
  let ⟨p, hp⟩ := h
  terminal_rooted_four_thirds g hl o ⟨p, hp.terminal⟩ r c hsym hz ht

/-- One root has an incident price equal to or above the mean. -/
theorem exists_root_price (g : E → V × V) (c : V → V → ℝ)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hsym : ∀ i j, c i j = c j i) :
    ∃ o : V, 4 * objective c (graphPoint 4 g) / Fintype.card V ≤
      ∑ e, if (g e).1 = o ∨ (g e).2 = o then c (g e).1 (g e).2 else 0 := by
  classical
  let w (e : E) := c (g e).1 (g e).2
  let q (o : V) := ∑ e, if (g e).1 = o ∨ (g e).2 = o then w e else 0
  have hsum : ∑ o, q o = 2 * ∑ e, w e := by
    unfold q
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro e _
    have he : ({(g e).1, (g e).2} : Finset V).card = 2 := card_pair (hl e)
    calc
      (∑ o, if (g e).1 = o ∨ (g e).2 = o then w e else 0) =
          ∑ o ∈ ({(g e).1, (g e).2} : Finset V), w e := by
        rw [← sum_filter]
        apply sum_congr
        · ext o
          simp [eq_comm, or_comm]
        · intros
          rfl
      _ = 2 * w e := by simp [he]
  have hobj : 4 * objective c (graphPoint 4 g) = 2 * ∑ e, w e := by
    rw [graphPoint_cost 4 g c hsym]
    change 4 * ((2 / (4 : ℝ)) * ∑ e, w e) = _
    ring
  by_contra! hn
  have hnq (o : V) : q o < 4 * objective c (graphPoint 4 g) / Fintype.card V := by
    simpa [q, w] using hn o
  have hlt : (∑ o, q o) < ∑ _o : V,
      4 * objective c (graphPoint 4 g) / Fintype.card V := by
    exact sum_lt_sum (fun o _ => (hnq o).le)
      ⟨Classical.choice inferInstance, mem_univ _, hnq _⟩
  rw [hsum, ← hobj] at hlt
  have hcard : (0 : ℝ) < Fintype.card V := by positivity
  simp only [sum_const, nsmul_eq_mul] at hlt
  rw [card_univ] at hlt
  have hcard' : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hcard
  have hcancel : (Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ hcard'
  have heq : (Fintype.card V : ℝ) *
      ((4 * objective c (graphPoint 4 g)) * (Fintype.card V : ℝ)⁻¹) =
      4 * objective c (graphPoint 4 g) := by
    calc
      _ = (4 * objective c (graphPoint 4 g)) *
          ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹) := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [div_eq_mul_inv, heq] at hlt
  exact (lt_irrefl _ hlt)

#print axioms terminal_rooted_four_thirds
#print axioms OrderedShore.rooted_four_thirds
#print axioms exists_root_price

end
end CutParityLaw
