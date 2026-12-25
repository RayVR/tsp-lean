import TriangleDistinct

/-!
# Connected ends from two disjoint sets

One binary selection connects the selected darts and the complement with the same set of edges.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

variable {I : Type} [Fintype I] [DecidableEq I]
    {R : Equiv.Perm (I × Bool)} {D B : Finset I}
    {F : Bool → Finset (I × Bool)}

omit [Fintype I] [DecidableEq I] in
private theorem majority_eq_of_same
    (htri : ∀ p, R (R (R p)) = p) (z : I → Bool) {p q : I × Bool}
    (h : Same R p q) : majority R z p = majority R z q := by
  rcases h with rfl | rfl | rfl
  · rfl
  · exact majority_rotate R z htri p
  · exact (majority_rotate R z htri p).trans (majority_rotate R z htri (R p))

omit [Fintype I] [DecidableEq I] in
private theorem majority_eq_of_incident
    (htri : ∀ p, R (R (R p)) = p) {z : I → Bool} {H : Finset (I × Bool)}
    (hH : ∀ p ∈ H, z p.1 = z (R p).1) {p : I × Bool}
    (hp : p ∈ H ∨ R (R p) ∈ H) : majority R z p = z p.1 := by
  rcases hp with hp | hp
  · simp [majority, hH p hp]
  · have h := hH (R (R p)) hp
    rw [htri] at h
    simp [majority, h]

omit [Fintype I] in
private theorem majority_at_port
    (htri : ∀ p, R (R (R p)) = p) (hd : Matching R D)
    {u z : I → Bool}
    (hodd : ∀ p, oddBit R D u p = true → z p.1 = z (R p).1)
    (i : I) : majority R z (i, u i) = z i := by
  by_cases hi : i ∈ D
  · have heq : z i = z (R (i, u i)).1 :=
      hodd (i, u i) (by simp [odd_marked hd u hi])
    simp [majority, heq]
  · exact unmarked_color htri hd (i, u i) hi (hodd _) (hodd _)

/-- A repair at specified ends connects the odd edges when the other ends are active or covered. -/
theorem connected_of_choice
    (htri : ∀ p, R (R (R p)) = p) (hd : Matching R D)
    {A : Finset (I × Bool)}
    (htree : ∀ f : I × Bool → Bool, (∀ p, f p = f (mark R B p)) →
        (∀ p, p.1 ∉ D ∨ p ∈ A → f p = f (p.1, !p.2)) → ∀ p q, f p = f q)
    (H : Finset (I × Bool))
    (hh : ∀ p ∈ A, p ∈ H ∨ R (R p) ∈ H)
    (u : I → Bool)
    (hu : ∀ p ∈ A, (!p.2) = u p.1 ∨ (p.1, !p.2) ∈ A) :
    Connected (edge R) ((univ.filter fun p => oddBit R D u p = true) ∪ H) := by
  intro z hz i j
  have hodd : ∀ p, oddBit R D u p = true → z p.1 = z (R p).1 := fun p hp =>
    hz p (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hp⟩))
  have hH : ∀ p ∈ H, z p.1 = z (R p).1 := fun p hp =>
    hz p (mem_union_right _ hp)
  have hconst := htree (majority R z)
    (fun p => majority_eq_of_same htri z (same_mark R B p))
    (by
      intro p hp
      rcases hp with hnot | hF
      · rw [unmarked_color htri hd p hnot (hodd _) (hodd _),
          unmarked_color htri hd (p.1, !p.2) hnot (hodd _) (hodd _)]
      · rw [majority_eq_of_incident htri hH (hh p hF)]
        rcases hu p hF with heq | hF'
        · rw [heq, majority_at_port htri hd hodd p.1]
        · rw [majority_eq_of_incident htri hH (hh _ hF')])
  have h := hconst (i, u i) (j, u j)
  rwa [majority_at_port htri hd hodd i, majority_at_port htri hd hodd j] at h

/-- One binary selection connects the selected darts and the complement with `H`. -/
theorem connect_ends
    (htri : ∀ p, R (R (R p)) = p) (hd : Matching R D)
    (hdis : Disjoint (F false) (F true))
    (htree : ∀ d (f : I × Bool → Bool), (∀ p, f p = f (mark R B p)) →
        (∀ p, p.1 ∉ D ∨ p ∈ F d → f p = f (p.1, !p.2)) → ∀ p q, f p = f q)
    (H : Finset (I × Bool))
    (hh : ∀ d, ∀ p ∈ F d, p ∈ H ∨ R (R p) ∈ H) :
    ∃ o : I → Bool, Connected (edge R) ((univ.filter fun p => oddBit R D o p = true) ∪ H) ∧
      Connected (edge R) ((univ.filter fun p => oddBit R D o p = true)ᶜ ∪ H) := by
  let o : I → Bool := fun i => decide ((i, false) ∈ F true ∨ (i, true) ∈ F false)
  refine ⟨o, ?_, ?_⟩
  · refine connected_of_choice htri hd (htree true) H (hh true) o ?_
    rintro ⟨i, b⟩ hb
    cases b
    · left
      simp [o, hb]
    · by_cases h0 : (i, false) ∈ F true
      · exact Or.inr h0
      · left
        have h1 : (i, true) ∉ F false := fun h => Finset.disjoint_left.mp hdis h hb
        simp [o, h0, h1]
  · have hcompl : (univ.filter fun p => oddBit R D o p = true)ᶜ =
        univ.filter fun p => oddBit R D (fun i => !o i) p = true := by
      ext p
      simp [odd_compl]
    rw [hcompl]
    refine connected_of_choice htri hd (htree false) H (hh false) (fun i => !o i) ?_
    rintro ⟨i, b⟩ hb
    cases b
    · by_cases h1 : (i, true) ∈ F false
      · exact Or.inr h1
      · left
        have h0 : (i, false) ∉ F true := fun h => Finset.disjoint_left.mp hdis hb h
        simp [o, h0, h1]
    · left
      simp [o, hb]

#print axioms connect_ends

end CutParityLaw.Triangles
