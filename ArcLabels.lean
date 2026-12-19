import ArcTours

/-!
# Labels on the sides of cycles

A selection of labels omits the sides with these labels.
Each triple specifies three labels of which the selection must contain one and only one.
The labels can describe three colors or three edges of a cut in a cubic graph.
-/

namespace PortArcs

open Finset FundamentalMatch FractionalCuts RailBridge.Subdivision

variable {V E : Type} {R : Equiv.Perm V}
    {M : V → V} {B : Finset V} {c : V → E} {T : E → E → E → Prop}

/-- The label at a vertex belongs to its outgoing side.
At each end of a core edge, the two incident labels must have the same third label.
For each other unit edge, the labels of the two arcs cannot occur together. -/
structure Labels (R : Equiv.Perm V) (M : V → V) (B : Finset V)
    (c : V → E) (T : E → E → E → Prop) : Prop where
  core : ∀ i ∈ B, ∃ e, T (c i) (c (R.symm i)) e ∧ T (c (M i)) (c (R.symm (M i))) e
  other : ∀ i ∉ B, c (R.symm i) = c i ∧ ∃ e, T (c i) (c (M i)) e
  distinct : ∀ i ∈ B, ∀ j ∈ B, R.SameCycle i j → i ≠ j → ∃ e, T (c i) (c j) e

variable [DecidableEq E]

/-- Each cycle has at most one arc of omitted sides. -/
theorem Labels.omission (h : Labels R M B c T) (F : Finset E)
    (hex : ∀ a b e, T a b e →
      (if a ∈ F then 1 else 0) + (if b ∈ F then 1 else 0) +
        (if e ∈ F then 1 else 0) = (1 : ℕ)) :
    Omission R M B (fun i => decide (c i ∈ F)) := by
  have apart (a b e) (ht : T a b e) : a ∈ F → b ∈ F → False := by
    intro ha hb
    have := hex a b e ht
    simp only [if_pos ha, if_pos hb] at this
    omega
  have mark (i : V) (h₁ : decide (c (R.symm i) ∈ F) = false)
      (h₂ : decide (c i ∈ F) = true) : i ∈ B := by
    by_contra hn
    rw [(h.other i hn).1, h₂] at h₁
    contradiction
  constructor
  · intro i j hij hi hi' hj hj'
    by_contra hne
    obtain ⟨e,he⟩ := h.distinct i (mark i hi hi') j (mark j hj hj') hij hne
    exact apart _ _ e he (of_decide_eq_true hi') (of_decide_eq_true hj')
  · intro i hi
    obtain ⟨e,he,_⟩ := h.core i hi
    simp only [decide_eq_false_iff_not]
    exact or_iff_not_imp_right.mpr fun ha => apart _ _ e he (not_not.mp ha)
  · intro i hi
    obtain ⟨e,h₁,h₂⟩ := h.core i hi
    have ha := hex _ _ _ h₁
    have hb := hex _ _ _ h₂
    simp only [decide_eq_true_eq]
    split_ifs at ha hb <;> simp_all
  · intro i hi
    obtain ⟨hprev,e,he⟩ := h.other i hi
    rw [hprev]
    simp only [true_and, decide_eq_false_iff_not]
    exact or_iff_not_imp_left.mpr fun ha => apart _ _ e he (not_not.mp ha)

variable [DecidableEq V]

/-- Equal label frequencies give the same edge counts for all costs. -/
theorem Labels.tours [Fintype V] (h : Labels R M B c T)
    {k : ℕ} (hk : 0 < k) (hR : ∀ i, R i ≠ i) (hM : IsMatching M) (hB : Core R M B)
    (F : Fin (3*k) → Finset E) (hf : ∀ e, (univ.filter fun j => e ∈ F j).card = k)
    (hex : ∀ j a b e, T a b e →
      (if a ∈ F j then 1 else 0) + (if b ∈ F j then 1 else 0) +
        (if e ∈ F j then 1 else 0) = (1 : ℕ)) (hn : 3 ≤ Fintype.card V) (r : V) :
    SubtourFeasible (table M R R.symm (1/2)) ∧ WalkBudget (table M R R.symm (1/2)) k ∧
      EqualTours r (table M R R.symm (1/2)) k := by
  refine arc_tours hk hR hM hB _ (fun j => h.omission (F j) (hex j)) ?_ hn r
  intro i
  simpa using hf (c i)

/-- Three colors suffice when the side labels at each core edge have the same missing color. -/
theorem three_colors [Fintype V] (hR : ∀ i, R i ≠ i) (hM : IsMatching M) (hB : Core R M B)
    (l : V → Fin 3) (h : Labels R M B l (fun a b e => a ≠ b ∧ a ≠ e ∧ b ≠ e))
    (hn : 3 ≤ Fintype.card V) (r : V) :
    SubtourFeasible (table M R R.symm (1/2)) ∧ WalkBudget (table M R R.symm (1/2)) 1 ∧
      EqualTours r (table M R R.symm (1/2)) 1 := by
  refine h.tours (k := 1) (by decide) hR hM hB (fun j => {j}) ?_ ?_ hn r
  · exact show ∀ i : Fin 3, (univ.filter fun j : Fin 3 => i ∈ ({j} : Finset _)).card = 1
      from by decide
  · decide +kernel

#print axioms Labels.omission
#print axioms Labels.tours
#print axioms three_colors

end PortArcs
