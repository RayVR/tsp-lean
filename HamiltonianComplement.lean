import LineCore

/-!
# A complementary core cover

Two complementary transverse Hamiltonian cores and the full core give three
connected even walks. Each port occurs twice.
-/

namespace RailBridge.Subdivision.LineCore

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- One switched edge joins two residual cycle paths. The hypothesis says that
the residual edges connect every pair inside each of the two blocks. -/
theorem two_cycle_switch_connected
    (R : Equiv.Perm (I × Bool)) (S T : Finset (I × Bool)) (C : Finset I)
    (hblocks : ∀ g : I → Bool,
      (∀ p ∈ S, g p.1 = g (R p).1) →
      ∀ i j, (i ∈ C ↔ j ∈ C) → g i = g j)
    (e : I × Bool) (he : e ∈ T)
    (hcross : (e.1 ∈ C) ≠ ((R e).1 ∈ C)) :
    Connected (fun p => (p.1, (R p).1)) (S ∪ T) := by
  intro g hg i j
  have hS : ∀ p ∈ S, g p.1 = g (R p).1 := by
    intro p hp
    exact hg p (mem_union_left T hp)
  have heq : g e.1 = g (R e).1 := hg e (mem_union_right S he)
  have hto (v : I) : g v = g e.1 := by
    by_cases hv : v ∈ C <;> by_cases ha : e.1 ∈ C
    · exact hblocks g hS v e.1 (by simp [hv, ha])
    · have hb : (R e).1 ∈ C := by simpa [ha] using hcross
      exact (hblocks g hS v (R e).1 (by simp [hv, hb])).trans heq.symm
    · have hb : (R e).1 ∉ C := by
        intro hb
        exact hcross (propext (by simp [ha, hb]))
      exact (hblocks g hS v (R e).1 (by simp [hv, hb])).trans heq.symm
    · exact hblocks g hS v e.1 (by simp [hv, ha])
  exact (hto i).trans (hto j).symm

/-- A connected transverse set and its connected complement give the ordinary
three-walk core cover. The first walk uses every core arc. -/
theorem split_cover_of_transverse_complement
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (P : Finset (I × Bool))
    (hP : Connected (fun p => (p.1, (R p).1)) P)
    (hPc : Connected (fun p => (p.1, (R p).1)) Pᶜ)
    (hside : ∀ i b, (side R (i, b) ∩ P).card = 1) : SplitCover R 1 := by
  let W : Fin 3 → Finset (I × Bool) := ![univ, P, Pᶜ]
  let f : Fin 3 → I × Bool → ℕ := fun j p => if p ∈ W j then 1 else 0
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i
    obtain ⟨hs0, hs1, hd, hu, _⟩ := split hR i
    rw [← hu, sum_union hd]
    have hPsum (b : Bool) :
        (∑ e ∈ side R (i, b), f (1 : Fin 3) e) = 1 := by
      simp only [f, sum_boole]
      simpa [W, filter_mem_eq_inter] using hside i b
    have hCsum (b : Bool) :
        (∑ e ∈ side R (i, b), f (2 : Fin 3) e) = 1 := by
      simp only [f, sum_boole]
      norm_cast
      simp only [filter_mem_eq_inter]
      change (side R (i, b) ∩ Pᶜ).card = 1
      have hc := card_sdiff_add_card_inter (side R (i, b)) P
      rw [show side R (i, b) ∩ Pᶜ = side R (i, b) \ P by ext; simp]
      have hb : (side R (i, b)).card = 2 := by cases b <;> assumption
      have hp := hside i b
      omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · simp only [f, W, Matrix.cons_val_zero, mem_univ, ↓reduceIte, sum_const,
        Nat.card_eq_fintype_card]
      rw [hs0, hs1]
      exact ⟨2, rfl⟩
    · rw [hPsum, hPsum]
      exact ⟨1, by omega⟩
    · rw [hCsum, hCsum]
      exact ⟨1, by omega⟩
  · intro i
    simp only [OddQuota, card_filter]
    change 2 ≤ ∑ j : Fin 3, if Odd (∑ e ∈ side R (i, false), f j e) then 1 else 0
    have hs := (split hR i).1
    have hp : (∑ e ∈ side R (i, false), f (1 : Fin 3) e) = 1 := by
      simp only [f, W, Matrix.cons_val_one, Matrix.cons_val_zero, sum_boole,
        filter_mem_eq_inter]
      simpa [inter_comm] using hside i false
    have hc : (∑ e ∈ side R (i, false), f (2 : Fin 3) e) = 1 := by
      simp only [f, sum_boole]
      norm_cast
      simp only [filter_mem_eq_inter]
      change (side R (i, false) ∩ Pᶜ).card = 1
      have hc := card_sdiff_add_card_inter (side R (i, false)) P
      rw [show side R (i, false) ∩ Pᶜ = side R (i, false) \ P by ext; simp]
      have hp := hside i false
      omega
    rw [Fin.sum_univ_three, hp, hc]
    simp
  · intro j
    have hs : (univ.filter fun p => 0 < f j p) = W j := by
      ext p
      by_cases hp : p ∈ W j <;> simp [f, hp]
    rw [hs]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · exact connected_mono hP (subset_univ _)
    · exact hP
    · exact hPc
  · intro j p
    dsimp [f]
    split <;> omega
  · intro p
    change (∑ j : Fin 3, f j p) ≤ 2
    rw [Fin.sum_univ_three]
    by_cases hp : p ∈ P <;> simp [f, W, hp]

/-- If both alternating arc sets of the rotation connect all labels, they give
the complementary transverse cores required by the cover. -/
theorem split_cover_of_alternating_rotation
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (t : I × Bool → Bool) (halt : ∀ p, t (R p) ≠ t p)
    (htrue : Connected (fun p => (p.1, (R p).1))
      (univ.filter fun p => t p = true))
    (hfalse : Connected (fun p => (p.1, (R p).1))
      (univ.filter fun p => t p = false)) : SplitCover R 1 := by
  let P := univ.filter fun p => t p = true
  have hPc : Pᶜ = univ.filter fun p => t p = false := by
    ext p
    cases h : t p <;> simp [P, h]
  apply split_cover_of_transverse_complement R hR P
  · exact htrue
  · rw [hPc]
    exact hfalse
  intro i b
  have hne : (i, b) ≠ R.symm (i, b) := by
    intro h
    have := congrArg R h
    simp only [R.apply_symm_apply] at this
    exact hR (i, b) (congrArg Prod.fst this.symm)
  have ht := halt (R.symm (i, b))
  simp only [R.apply_symm_apply] at ht
  cases h₁ : t (i, b) <;> cases h₂ : t (R.symm (i, b)) <;>
    simp_all [P, side, hne]

/-- Three connected even factors with empty triple intersection give a split cover.
At each vertex, two or more factors must cross each side oddly. -/
theorem split_cover_of_three_factors
    (R : Equiv.Perm (I × Bool)) (H K L : Finset (I × Bool))
    (hHconn : Connected (fun p => (p.1, (R p).1)) H)
    (hKconn : Connected (fun p => (p.1, (R p).1)) K)
    (hLconn : Connected (fun p => (p.1, (R p).1)) L)
    (hHeven : ∀ i, Even (incident R i ∩ H).card)
    (hKeven : ∀ i, Even (incident R i ∩ K).card)
    (hLeven : ∀ i, Even (incident R i ∩ L).card)
    (hcap : H ∩ K ∩ L = ∅)
    (htrans : ∀ i,
      (Odd (side R (i, false) ∩ H).card →
        Odd (side R (i, false) ∩ K).card ∨ Odd (side R (i, false) ∩ L).card) ∧
      (Even (side R (i, false) ∩ H).card →
        Odd (side R (i, false) ∩ K).card ∧ Odd (side R (i, false) ∩ L).card)) :
    SplitCover R 1 := by
  let W : Fin 3 → Finset (I × Bool) := ![H, K, L]
  let f : Fin 3 → I × Bool → ℕ := fun j p => if p ∈ W j then 1 else 0
  have sum_indicator (S X : Finset (I × Bool)) :
      (∑ p ∈ S, if p ∈ X then (1 : ℕ) else 0) = (S ∩ X).card := by
    rw [sum_boole]
    simp [filter_mem_eq_inter]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · simpa [f, W, sum_indicator] using hHeven i
    · simpa [f, W, sum_indicator] using hKeven i
    · simpa [f, W, sum_indicator] using hLeven i
  · intro i
    rw [card_filter]
    change 2 ≤ ∑ j : Fin 3,
      if Odd (∑ p ∈ side R (i, false), f j p) then 1 else 0
    have hs (X : Finset (I × Bool)) :
        (∑ p ∈ side R (i, false), if p ∈ X then (1 : ℕ) else 0) =
          (side R (i, false) ∩ X).card := sum_indicator _ _
    have h0 : (∑ p ∈ side R (i, false), f (0 : Fin 3) p) =
        (side R (i, false) ∩ H).card := by simp [f, W, hs H]
    have h1 : (∑ p ∈ side R (i, false), f (1 : Fin 3) p) =
        (side R (i, false) ∩ K).card := by simp [f, W, hs K]
    have h2 : (∑ p ∈ side R (i, false), f (2 : Fin 3) p) =
        (side R (i, false) ∩ L).card := by simp [f, W, hs L]
    rw [Fin.sum_univ_three, h0, h1, h2]
    by_cases he : Even (side R (i, false) ∩ H).card
    · have hn : ¬ Odd (side R (i, false) ∩ H).card := Nat.not_odd_iff_even.mpr he
      obtain ⟨hk, hl⟩ := (htrans i).2 he
      simp [hn, hk, hl]
    · have ho : Odd (side R (i, false) ∩ H).card := Nat.not_even_iff_odd.mp he
      rcases (htrans i).1 ho with hk | hl
      · simp [ho, hk]
      · simp [ho, hl]
  · intro j
    have hs : (univ.filter fun p => 0 < f j p) = W j := by
      ext p
      by_cases hp : p ∈ W j <;> simp [f, hp]
    rw [hs]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · exact hHconn
    · exact hKconn
    · exact hLconn
  · intro j p
    dsimp [f]
    split <;> omega
  · intro p
    change (∑ j : Fin 3, f j p) ≤ 2
    rw [Fin.sum_univ_three]
    by_cases hh : p ∈ H <;> by_cases hk : p ∈ K <;> by_cases hl : p ∈ L
    · exfalso
      have hp : p ∈ H ∩ K ∩ L := by simp [hh, hk, hl]
      rw [hcap] at hp
      exact not_mem_empty p hp
    all_goals simp [f, W, hh, hk, hl]

#print axioms split_cover_of_transverse_complement
#print axioms split_cover_of_alternating_rotation
#print axioms split_cover_of_three_factors
#print axioms two_cycle_switch_connected

end
end RailBridge.Subdivision.LineCore
