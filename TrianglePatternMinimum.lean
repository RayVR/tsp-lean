import TrianglePatterns
import TriangleCuts
import TriangleMatching
import TriangleLists

/-!
# A minimum triangle pattern

The minimum connector count for perfect matchings gives a bound at each length.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem witness_pattern
    (R : Equiv.Perm (I × Bool))
    (h2 : ∀ f : I × Bool → Bool, PathSubtour.Nonconstant f →
      (∀ p, f p = f (R p)) →
      2 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    {D : Finset I} (hD : Matching R D) {d : ℕ}
    (hd : D.card = d) (hd0 : 0 < d) :
    ∃ A F, TrianglePattern R D A F ∧ F.card ≤ d - 1 := by
  have hDn : D.Nonempty := card_pos.mp (hd.symm ▸ hd0)
  let i : I := hDn.choose
  have hi : i ∈ D := hDn.choose_spec
  let F := D.erase i
  refine ⟨univ, F, ?_, ?_⟩
  · constructor
    · intro p
      exact Or.inl (hD p)
    · intro p
      simp
    · intro j
      simp
    · intro j hj
      simp
    · intro j hj
      exact ⟨(mem_erase.mp hj).2, by simp, by simp⟩
    · intro g hcap hrail p _ q _
      by_contra hpq
      have hnc : PathSubtour.Nonconstant g := ⟨p, q, hpq⟩
      have hlo := h2 g hnc hcap
      have hone (j : I)
          (hj : j ∈ univ.filter fun j => g (j, false) ≠ g (j, true)) : j = i := by
        have hne := (mem_filter.mp hj).2
        by_contra hji
        apply hne
        apply hrail j
        by_cases hjD : j ∈ D
        · exact Or.inr (mem_erase.mpr ⟨hji, hjD⟩)
        · exact Or.inl hjD
      have hhi : (univ.filter fun j => g (j, false) ≠ g (j, true)).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        exact (hone a ha).trans (hone b hb).symm
      omega
  · simp [F, card_erase_of_mem hi, hd]

/-- A matching pattern without connectors exists if and only if
some perfect matching has a connected complement. -/
theorem zero_pattern_iff_connected_complement (R : Equiv.Perm (I × Bool)) :
    (∃ D A, Matching R D ∧ TrianglePattern R D A ∅) ↔
    ∃ D, Matching R D ∧
      ∀ g : I × Bool → Bool, (∀ p, g p = g (R p)) →
        (∀ i, i ∉ D → g (i, false) = g (i, true)) →
        ∀ p q, g p = g q := by
  constructor
  · rintro ⟨D, A, hD, hP⟩
    refine ⟨D, hD, ?_⟩
    intro g hcap hrail p q
    have hall (s : I × Bool) : s ∈ A := by
      have hodd : s.1 ∉ D ∨ (R s).1 ∉ D := by
        by_cases hs : s.1 ∈ D
        · exact Or.inr fun hr => by
            have h := hD s
            unfold Hits at h
            simp [hs, hr] at h
            omega
        · exact Or.inl hs
      have end_mem (t : I × Bool)
          (h : (t.1, false) ∈ A ∧ (t.1, true) ∈ A) : t ∈ A := by
        rcases t with ⟨j, b⟩
        cases b
        · exact h.1
        · exact h.2
      rcases hodd with hs | hs
      · have ha := hP.odd s.1 hs
        exact end_mem s ha
      · have ha := hP.odd (R s).1 hs
        have hRs : R s ∈ A := end_mem (R s) ha
        exact (hP.rotate s).mp hRs
    apply hP.connected g hcap
    · intro i hi
      rcases hi with hi | hi
      · exact hrail i hi
      · simp at hi
    · exact hall p
    · exact hall q
  · rintro ⟨D, hD, hc⟩
    refine ⟨D, univ, hD, ?_⟩
    constructor
    · intro p
      exact Or.inl (hD p)
    · simp
    · simp
    · simp
    · simp
    · intro g hcap hrail p _ q _
      apply hc g hcap
      intro i hi
      exact hrail i (Or.inl hi)

/-- The minimum connector count gives a sharp bound on long rails. -/
theorem triangle_pattern_minimum
    (R : Equiv.Perm (I × Bool))
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h2 : ∀ f : I × Bool → Bool, PathSubtour.Nonconstant f →
      (∀ p, f p = f (R p)) →
      2 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    (htri : ∀ p, R (R (R p)) = p)
    (d : ℕ) (hd : Fintype.card I = 3 * d) (hd0 : 0 < d) :
    ∃ D A F,
      Matching R D ∧ TrianglePattern R D A F ∧ F.card ≤ d - 1 ∧
      (∀ D' A' F', Matching R D' → TrianglePattern R D' A' F' → F.card ≤ F'.card) ∧
      ∀ n D' A' F',
        TrianglePattern R D' A' F' →
        d * n + min n (2 * F.card) ≤ D'.card * n + 2 * F'.card := by
  classical
  have h4 := (triangle_cut_iff R hR htri).mp h2
  obtain ⟨D0, hD0, _⟩ := RailBridge.cheap_triangle_matching R hR h4 htri
    (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
  have hD0card : D0.card = d := by
    have h := Matching.card hD0
    rw [hd] at h
    omega
  obtain ⟨A0, F0, hP0, hF0⟩ := witness_pattern R h2 hD0 hD0card hd0
  let Good := fun m : ℕ => ∃ D A F,
    Matching R D ∧ TrianglePattern R D A F ∧ F.card = m
  have hgood : ∃ m, Good m := ⟨F0.card, D0, A0, F0, hD0, hP0, rfl⟩
  obtain ⟨D, A, F, hD, hP, hFm⟩ := Nat.find_spec hgood
  have hmin {D' A' F'} (hD' : Matching R D')
      (hP' : TrianglePattern R D' A' F') : F.card ≤ F'.card := by
    rw [hFm]
    exact Nat.find_min' hgood ⟨D', A', F', hD', hP', rfl⟩
  have hF : F.card ≤ d - 1 := by
    exact (hmin hD0 hP0).trans hF0
  refine ⟨D, A, F, hD, hP, hF, fun _ _ _ => hmin, ?_⟩
  intro n D' A' F' hP'
  have hhit : ∀ p, 1 ≤ Hits R D' p := by
    intro p
    rcases hP'.hits p with h | h <;> omega
  have hcard : d ≤ D'.card := by
    have h := (matching_criterion hhit).1
    rw [hd] at h
    omega
  by_cases heq : D'.card = d
  · have hD' : Matching R D' := by
      apply (matching_criterion hhit).2
      rw [hd, heq]
    have hm := hmin hD' hP'
    rw [heq]
    exact Nat.add_le_add_left ((min_le_right _ _).trans (Nat.mul_le_mul_left 2 hm)) _
  · have hmore : d + 1 ≤ D'.card := by omega
    have hmul : (d + 1) * n ≤ D'.card * n :=
      Nat.mul_le_mul_right n hmore
    calc
      d * n + min n (2 * F.card) ≤ d * n + n := Nat.add_le_add_left (min_le_left _ _) _
      _ = (d + 1) * n := by rw [Nat.add_mul, one_mul]
      _ ≤ D'.card * n := hmul
      _ ≤ D'.card * n + 2 * F'.card := Nat.le_add_right _ _

#print axioms triangle_pattern_minimum
#print axioms zero_pattern_iff_connected_complement

end

end RailBridge.Subdivision
