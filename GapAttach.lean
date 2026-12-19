import GapPorts

/-!
# Attachment for doubled rails

A cut with equal values on each selected side respects each pair at each site.
Select one end index with the smaller total fee on the gaps that are not used.
For each doubled rail at that end, add an adjacent side with the smaller weight.
-/

namespace CircuitSwitch.Gaps

open Finset RailBridge

variable {I E : Type} [Fintype I] [DecidableEq E]
  {C : Equiv.Perm (E × Bool)} {M : Finset E} {r : I × Fin 4 → E × Bool}

/-- A cut with equal values on each selected side respects each pair. -/
theorem pairs_of_sides (h : Gaps C M r) {d : I → Bool} {g : E → Bool}
    (hs : ∀ z ∈ sides C M r d, g (tags C z).1 = g (tags C z).2) (i : I) :
    Pairs (d i) (g ∘ rail r i) := by
  have hstep (k : Fin 4) (hk : useGap (d i) k = true) :
      g (rail r i k) = g (rail r i (k + 1)) := by
    have hu : (i, k) ∈ used d := mem_filter.mpr ⟨mem_univ _, hk⟩
    have h1 : g (r (i, k)).1 = g (C (r (i, k))).1 :=
      hs (r (i, k)) (mem_union_left _ (mem_image_of_mem r hu))
    have hnext := h.next i k
    by_cases hm : (C (r (i, k))).1 ∈ M
    · rw [if_pos hm] at hnext
      have h2 : g (C (r (i, k))).1 = g (C (C (r (i, k)))).1 :=
        hs (C (r (i, k))) (mem_union_right _
          (mem_image_of_mem (C ∘ r) (mem_filter.mpr ⟨hu, hm⟩)))
      simpa [rail, hnext] using h1.trans h2
    · rw [if_neg hm] at hnext
      simpa [rail, hnext] using h1
  cases hb : d i
  · exact ⟨(hstep 3 (by simp [hb, useGap])).symm, hstep 1 (by simp [hb, useGap])⟩
  · exact ⟨hstep 0 (by simp [hb, useGap]), hstep 2 (by simp [hb, useGap])⟩

/-- Each doubled rail connects through one selected end.
If a gap is not used at that end, `F` must contain an adjacent side. -/
theorem connected (h : Gaps C M r) {d : I → Bool} (hd : Single (rail r) d)
    (b : Bool) (F : Finset (E × Bool))
    (hf : ∀ u : I × Fin 4, (C (r u)).1 ∈ M → (C (r u)).2 = b →
      useGap (d u.1) u.2 = false → r u ∈ F ∨ C (r u) ∈ F) :
    RailBridge.Connected (tags C) (sides C M r d ∪ F) := by
  intro g hg u v
  have hs : ∀ z ∈ sides C M r d, g (tags C z).1 = g (tags C z).2 :=
    fun z hz => hg z (mem_union_left F hz)
  have hc := hd g (pairs_of_sides h hs)
  have hr (e : E) : ∃ i k, g e = g (rail r i k) := by
    by_cases he : e ∈ M
    · obtain ⟨⟨i, k⟩, hu⟩ := h.marked (e, b) he
      have hm : (C (r (i, k))).1 ∈ M := by simpa [hu] using he
      have hb : (C (r (i, k))).2 = b := by simp [hu]
      have hx : r (i, k) ∈ sides C M r d ∪ F ∨ C (r (i, k)) ∈ sides C M r d ∪ F := by
        cases huse : useGap (d i) k with
        | true =>
          exact .inl (mem_union_left F (mem_union_left _
            (mem_image_of_mem r (mem_filter.mpr ⟨mem_univ _, huse⟩))))
        | false =>
          exact (hf (i, k) hm hb huse).imp (mem_union_right _) (mem_union_right _)
      rcases hx with h1 | h2
      · have hlink : g (r (i, k)).1 = g (C (r (i, k))).1 := hg _ h1
        exact ⟨i, k, by simpa [rail, hu] using hlink.symm⟩
      · have hlink : g (C (r (i, k))).1 = g (C (C (r (i, k)))).1 := hg _ h2
        have hnext := h.next i k
        rw [if_pos hm] at hnext
        rw [hnext, hu] at hlink
        exact ⟨i, k + 1, hlink⟩
    · obtain ⟨⟨i, k⟩, hu⟩ := (h.cover (e, b)).mp he
      exact ⟨i, k, by simp [rail, hu]⟩
  obtain ⟨i, k, hi⟩ := hr u
  obtain ⟨j, l, hj⟩ := hr v
  exact hi.trans ((hc i j k l).trans hj.symm)

theorem choose_end {α : Type} [Fintype α] (a : α → Bool) (w : α → ℝ) :
    ∃ b, 2 * (∑ u, if a u = b then w u else 0) ≤ ∑ u, w u := by
  let c := fun b => ∑ u, if a u = b then w u else 0
  have h : c false + c true = ∑ u, w u := by
    unfold c
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    cases a u <;> simp
  rcases le_total (c false) (c true) with ha | ha
  · exact ⟨false, show 2 * c false ≤ _ by linarith⟩
  · exact ⟨true, show 2 * c true ≤ _ by linarith⟩

/-- An attachment set connects all rails.
Twice its total weight is less than or equal to the sum of fees on the gaps that are not used. -/
theorem attach (h : Gaps C M r) {d : I → Bool} (hd : Single (rail r) d)
    (w : E × Bool → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ F, RailBridge.Connected (tags C) (sides C M r d ∪ F) ∧
      (∑ z ∈ F, 2 * w z) ≤ ∑ i, ∑ k, if useGap (d i) k then 0 else fee C M r w (i,k) := by
  let a : I × Fin 4 → Bool := fun u => (C (r u)).2
  let c : I × Fin 4 → ℝ := fun u => if useGap (d u.1) u.2 then 0 else fee C M r w u
  obtain ⟨b, hb⟩ := choose_end a c
  let f : I × Fin 4 → E × Bool := fun u => if w (r u) ≤ w (C (r u)) then r u else C (r u)
  let U : Finset (I × Fin 4) :=
    univ.filter fun u => (C (r u)).1 ∈ M ∧ a u = b ∧ useGap (d u.1) u.2 = false
  refine ⟨U.image f, connected h hd b _ ?_, ?_⟩
  · intro u hm ha huse
    have hu : f u ∈ U.image f :=
      mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _, hm, ha, huse⟩)
    unfold f at hu
    split at hu
    · exact .inl hu
    · exact .inr hu
  · have hwf (u : I × Fin 4) : w (f u) = tip C w (C (r u)) := by
      simp [f, tip, min_def, apply_ite w]
    have hsum : (∑ u ∈ U, w (f u)) = ∑ u, if a u = b then c u else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hm : (C (r u)).1 ∈ M <;> by_cases ha : a u = b <;>
        cases huse : useGap (d u.1) u.2 <;>
        simp [c, fee, hm, ha, huse, hwf]
    calc
      (∑ z ∈ U.image f, 2 * w z) ≤ ∑ u ∈ U, 2 * w (f u) :=
        sum_image_le_of_nonneg fun z _ => mul_nonneg (by norm_num) (hw z)
      _ = 2 * ∑ u ∈ U, w (f u) := by rw [← mul_sum]
      _ = 2 * ∑ u, if a u = b then c u else 0 := by rw [hsum]
      _ ≤ ∑ u, c u := hb
      _ = ∑ i, ∑ k, if useGap (d i) k then 0 else fee C M r w (i,k) := by
        rw [Fintype.sum_prod_type]

#print axioms pairs_of_sides
#print axioms connected
#print axioms attach

end CircuitSwitch.Gaps
