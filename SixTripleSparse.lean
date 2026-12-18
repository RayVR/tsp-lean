import TripleFactors
import TripleRow

/-!
# Sparse triple constraints on six vertices

For six vertices, pair and triple bounds give each proper internal-mass
constraint. Four-vertex sets reduce to the edge on their two-vertex complement.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem repeated_zero
    (harms : ∀ v a b, U v a b = U v b a)
    (hcenters : ∀ v a b, U v a b = U a v b)
    (hdiag : ∀ v a, U v a a = 0) {v a b : V}
    (h : v = a ∨ v = b ∨ a = b) : U v a b = 0 := by
  rcases h with rfl | rfl | rfl
  · rw [harms, hcenters, hdiag]
  · rw [hcenters, hdiag]
  · exact hdiag _ _

omit [Fintype V] in
private theorem tripleMass_pair
    (harms : ∀ v a b, U v a b = U v b a)
    (hcenters : ∀ v a b, U v a b = U a v b)
    (hdiag : ∀ v a, U v a a = 0) {a b : V} :
    tripleMass U {a, b} = 0 := by
  by_cases hab : a = b
  · subst b
    simp [tripleMass, hdiag]
  · unfold tripleMass
    simp [hab, repeated_zero harms hcenters hdiag]

omit [Fintype V] in
private theorem tripleMass_three_le
    (harms : ∀ v a b, U v a b = U v b a)
    (hcenters : ∀ v a b, U v a b = U a v b)
    (hdiag : ∀ v a, U v a a = 0)
    (hentry : ∀ v a b, U v a b ≤ 1 / 3) (a b c : V) :
    tripleMass U {a, b, c} ≤ 2 := by
  by_cases hab : a = b
  · subst b
    rw [insert_eq_self.mpr (mem_insert_self _ _), tripleMass_pair harms hcenters hdiag]
    norm_num
  by_cases hac : a = c
  · subst c
    rw [show ({a, b, a} : Finset V) = {a, b} by ext; simp [or_comm],
      tripleMass_pair harms hcenters hdiag]
    norm_num
  by_cases hbc : b = c
  · subst c
    rw [show ({a, b, b} : Finset V) = {a, b} by ext; simp [or_comm],
      tripleMass_pair harms hcenters hdiag]
    norm_num
  unfold tripleMass
  simp [hab, hac, hbc, repeated_zero harms hcenters hdiag]
  have h1 := hentry a b c
  have h2 : U a c b = U a b c := (harms a b c).symm
  have h3 : U b a c = U a b c := (hcenters a b c).symm
  have h4 : U b c a = U a b c := by rw [harms]; exact h3
  have h5 : U c a b = U a b c := (hcenters c a b).trans h2
  have h6 : U c b a = U a b c := (hcenters c b a).trans h4
  rw [h2, h3, h4, h5, h6]
  linarith

private theorem mass_card_four
    (hn : Fintype.card V = 6)
    (harms : ∀ v a b, U v a b = U v b a)
    (hcenters : ∀ v a b, U v a b = U a v b)
    (hdiag : ∀ v a, U v a a = 0)
    (hdegree : ∀ v, ∑ a, used U v a = 2)
    (hedge : ∀ a b, used U a b ≤ 2 / 3)
    (S : Finset V) (hS : S.card = 4) : tripleMass U S ≤ 4 := by
  have hc : Sᶜ.card = 2 := by rw [card_compl, hn, hS]
  obtain ⟨a, b, hab, hcomp⟩ := card_eq_two.mp hc
  have ha : a ∉ S := by
    have : a ∈ Sᶜ := by rw [hcomp]; simp
    simpa using this
  have hb : b ∉ S := by
    have : b ∈ Sᶜ := by rw [hcomp]; simp
    simpa using this
  have hSeq : S = (univ.erase a).erase b := by
    ext x
    have hx := congrArg (x ∈ ·) hcomp
    simp at hx ⊢
    tauto
  have hmassA : tripleMass U (univ.erase a) = 6 := by
    have h := defect_erase_eq_zero harms hcenters hdiag hdegree a
    unfold defect at h
    rw [card_erase_of_mem (mem_univ a), card_univ, hn] at h
    norm_num at h ⊢
    linarith
  have hsplit := tripleMass_erase harms hcenters hdiag (univ.erase a)
    (show b ∈ univ.erase a by simp [hab.symm])
  rw [hSeq]
  have hrow : (∑ x ∈ univ.erase a, ∑ y ∈ univ.erase a, U b x y) =
      2 - 2 * used U b a := by
    have htotal : (∑ x, ∑ y, U b x y) = 2 := by simpa [used] using hdegree b
    have hfirst : (∑ y, U b a y) = used U b a := rfl
    have hsecond : (∑ x, U b x a) = used U b a := by
      unfold used
      apply sum_congr rfl
      intro x _
      rw [harms b x a, hcenters b a x]
    have hfirstErase : (∑ y ∈ univ.erase a, U b a y) = used U b a := by
      have h := sum_erase_add univ (fun y => U b a y) (mem_univ a)
      change (∑ y ∈ univ.erase a, U b a y) + U b a a = ∑ y, U b a y at h
      rw [hdiag b a, add_zero, hfirst] at h
      exact h
    have hsecondErase : (∑ x ∈ univ.erase a, U b x a) = used U b a := by
      have h := sum_erase_add univ (fun x => U b x a) (mem_univ a)
      change (∑ x ∈ univ.erase a, U b x a) + U b a a = ∑ x, U b x a at h
      rw [hdiag b a, add_zero, hsecond] at h
      exact h
    rw [← sum_erase_add univ (fun x => ∑ y, U b x y) (mem_univ a)] at htotal
    simp_rw [← sum_erase_add univ (fun y => U b _ y) (mem_univ a)] at htotal
    rw [sum_add_distrib, hfirstErase, hsecondErase, hdiag] at htotal
    linarith
  rw [hmassA, hrow] at hsplit
  linarith [hedge b a]

theorem sparse_of_six
    (hn : Fintype.card V = 6)
    (harms : ∀ v a b, U v a b = U v b a)
    (hcenters : ∀ v a b, U v a b = U a v b)
    (hdiag : ∀ v a, U v a a = 0)
    (hdegree : ∀ v, ∑ a, used U v a = 2)
    (hentry : ∀ v a b, U v a b ≤ 1 / 3)
    (hedge : ∀ a b, used U a b ≤ 2 / 3) :
    ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
      tripleMass U S ≤ 2 * ((S.card : ℝ) - 2) := by
  intro S h2 hp
  have hle : S.card ≤ 5 := by
    have hlt : S.card < Fintype.card V := (card_lt_iff_ne_univ S).mpr hp
    omega
  interval_cases hcard : S.card
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
    rw [tripleMass_pair harms hcenters hdiag]
    norm_num
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
    norm_num
    exact tripleMass_three_le harms hcenters hdiag hentry a b c
  · norm_num
    exact mass_card_four hn harms hcenters hdiag hdegree hedge S hcard
  · have hc : Sᶜ.card = 1 := by rw [card_compl, hn, hcard]
    obtain ⟨v, hv⟩ := card_eq_one.mp hc
    have hS : S = univ.erase v := by
      ext x
      have := congrArg (x ∈ ·) hv
      simp only [mem_compl, mem_singleton] at this
      simp only [mem_erase, mem_univ, true_and]
      tauto
    rw [hS]
    have h := defect_erase_eq_zero harms hcenters hdiag hdegree v
    unfold defect at h
    rw [card_erase_of_mem (mem_univ v), card_univ, hn] at h
    norm_num at h ⊢
    linarith

#print axioms sparse_of_six

end

end FractionalCuts
