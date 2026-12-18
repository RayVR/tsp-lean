import SquarePorts

namespace RailBridge

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem square_fiber_two (z : Bool → Bool → Bool) (k d : Bool)
    (h : z k d ≠ z (!k) (k ^^ d)) :
    2 ≤ ∑ a : Bool, ∑ b : Bool,
      if z a b ≠ z (!a) (a ^^ b) then (1 : ℕ) else 0 := by
  cases h₀₀ : z false false <;> cases h₀₁ : z false true <;>
    cases h₁₀ : z true false <;> cases h₁₁ : z true true <;>
    cases k <;> cases d <;> simp_all [Fintype.sum_bool]

private theorem two_terms_le_sum (F : I → ℕ) {i j : I} (hij : i ≠ j)
    (hi : 2 ≤ F i) (hj : 2 ≤ F j) : 4 ≤ ∑ k, F k := by
  have hji : j ∈ (univ.erase i : Finset I) := by simp [hij.symm]
  have hjle : F j ≤ ∑ k ∈ (univ.erase i : Finset I), F k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hji
  rw [← Finset.sum_erase_add (s := univ) (f := F) (mem_univ i)]
  omega

omit [DecidableEq I] in
theorem triangle_cross (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (g : I × Bool → Bool) (hg : ∀ p, g p = g (R p))
    (hne : PathSubtour.Nonconstant g) :
    2 ≤ (univ.filter fun i ↦ g (i, false) ≠ g (i, true)).card := by
  classical
  let D := univ.filter fun i ↦ g (i, false) ≠ g (i, true)
  by_contra hsmall
  change ¬ 2 ≤ D.card at hsmall
  have hlt : D.card < 2 := by omega
  let f : I → Bool := fun i ↦ g (i, false)
  have hfnon : PathSubtour.Nonconstant f := by
    by_cases hnon : PathSubtour.Nonconstant f
    · exact hnon
    have hall : ∀ i j, f i = f j := by
      intro i j
      exact Classical.not_not.mp (not_exists.mp (not_exists.mp hnon i) j)
    obtain ⟨p, q, hpq⟩ := hne
    have hbad : ∃ x, g x ≠ f x.1 := by
      by_contra hnone
      have heq (x) : g x = f x.1 := Classical.not_not.mp (not_exists.mp hnone x)
      exact hpq ((heq p).trans ((hall _ _).trans (heq q).symm))
    obtain ⟨p, hp⟩ := hbad
    have bad_mem (x : I × Bool) (hx : g x ≠ f x.1) : x.1 ∈ D := by
      change x.1 ∈ univ.filter fun i ↦ g (i, false) ≠ g (i, true)
      simp only [mem_filter, mem_univ, true_and]
      obtain ⟨i, b⟩ := x
      cases b
      · exfalso
        apply hx
        rfl
      · change g (i, false) ≠ g (i, true)
        exact fun h ↦ hx h.symm
    have hpD : p.1 ∈ D := bad_mem p hp
    have hRpD : (R p).1 ∈ D := by
      apply bad_mem
      intro heq
      apply hp
      exact (hg p).trans (heq.trans (hall _ _))
    have hneLabels : p.1 ≠ (R p).1 := hR p
    have hpair : ({p.1, (R p).1} : Finset I) ⊆ D := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hpD
      · exact hRpD
    have : 2 ≤ D.card := by
      rw [← Finset.card_pair hneLabels]
      exact card_le_card hpair
    omega
  have hlarge := h4 f hfnon
  by_cases hD0 : D = ∅
  · have hsame (i : I) : g (i, false) = g (i, true) := by
      have hi : i ∉ D := by simp [hD0]
      simpa [D] using hi
    have hedge (p : I × Bool) : f p.1 = f (R p).1 := by
      have hp : f p.1 = g p := by
        obtain ⟨i, b⟩ := p
        cases b
        · rfl
        · exact hsame i
      have hRp : g (R p) = f (R p).1 := by
        obtain ⟨i, b⟩ := R p
        cases b
        · rfl
        · exact (hsame i).symm
      exact hp.trans ((hg p).trans hRp)
    have hempty : (univ.filter fun p : I × Bool ↦ f p.1 ≠ f (R p).1) = ∅ := by
      ext p
      simp only [mem_filter, mem_univ, true_and, Finset.not_mem_empty, iff_false]
      exact fun h ↦ h (hedge p)
    rw [hempty] at hlarge
    simp at hlarge
  · have hDpos : 0 < D.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hD0)
    have hDone : D.card = 1 := by omega
    obtain ⟨i, hi⟩ := card_eq_one.mp hDone
    let p : I × Bool := (i, true)
    have hbad (x : I × Bool) (hx : x ≠ p) : g x = f x.1 := by
      obtain ⟨j, b⟩ := x
      cases b
      · rfl
      · have hji : j ≠ i := by
          intro h
          apply hx
          simp [p, h]
        have hj : j ∉ D := by simp [hi, hji]
        have heq : g (j, false) = g (j, true) := by
          apply Classical.not_not.mp
          simpa [D] using hj
        exact heq.symm
    have hsub : (univ.filter fun x : I × Bool ↦ f x.1 ≠ f (R x).1) ⊆
        {p, R.symm p} := by
      intro x hx
      have hchange := (mem_filter.mp hx).2
      by_cases hxp : x = p
      · simp [hxp]
      by_cases hRxp : R x = p
      · have : x = R.symm p := by
          apply R.injective
          simp [hRxp]
        simp [this]
      exfalso
      exact hchange ((hbad x hxp).symm.trans ((hg x).trans (hbad (R x) hRxp)))
    have hcard : (univ.filter fun x : I × Bool ↦ f x.1 ≠ f (R x).1).card ≤ 2 := by
      calc
        _ ≤ ({p, R.symm p} : Finset (I × Bool)).card := card_le_card hsub
        _ ≤ 2 := by
          simpa using (Finset.card_insert_le p ({R.symm p} : Finset (I × Bool)))
    omega

omit [Fintype I] [DecidableEq I] in
private theorem divided_step (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (g : I × Bool → Bool) (p : I × Bool)
    (h : g (R p) ≠ g (R (R p))) :
    g (squareSlots R t (p.1, false, p.2)).1 ≠
      g (squareSlots R t (p.1, true, p.2)).1 := by
  rw [squareSlots_apply, squareSlots_apply]
  cases ht : t p
  · simpa [sidePort, ht] using h
  · simpa [sidePort, ht] using h.symm

omit [Fintype I] [DecidableEq I] in
private theorem twin_step (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (g : I × Bool → Bool) (hg : ∀ p, g p = g (R p)) (i : I)
    (h : g (i, false) ≠ g (i, true)) :
    g (squareSlots R t (i, true, false)).1 ≠
      g (squareSlots R t (i, false, true)).1 := by
  let p : I × Bool := (i, false)
  have hside (q : I × Bool) (k : Bool) : g (sidePort R t q k).1 = g q := by
    cases hk : k <;> cases ht : t q <;> simp [sidePort, hk, ht]
    all_goals first | exact (hg q).symm | exact ((hg q).trans (hg (R q))).symm
  rw [squareSlots_apply, squareSlots_apply]
  exact fun heq ↦ h ((hside p true).symm.trans (heq.trans (hside (twin p) false)))

theorem squareCaps_four
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (t : I × Bool → Bool) :
    ∀ g : I × Bool → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : (I × Bool) × Bool ↦
        g j.1 ≠ g (squareCaps R t j).1).card := by
  intro g hg
  let z : I → Bool → Bool → Bool := fun i k d ↦
    g (squareSlots R t (i, k, d)).1
  let F : I → ℕ := fun i ↦ ∑ k : Bool, ∑ d : Bool,
    if z i k d ≠ z i (!k) (k ^^ d) then 1 else 0
  have hcount : (univ.filter fun j : (I × Bool) × Bool ↦
      g j.1 ≠ g (squareCaps R t j).1).card = ∑ i, F i := by
    rw [Finset.card_filter]
    rw [← Equiv.sum_comp (squareSlots R t)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    simp only [F, z, squareCaps, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro d _
    rfl
  by_cases hdiv : ∃ p, g (R p) ≠ g (R (R p))
  · obtain ⟨p, hp⟩ := hdiv
    have hother : g (R (R p)) ≠ g p ∨ g p ≠ g (R p) := by
      by_cases h : g (R (R p)) = g p
      · exact Or.inr (fun he ↦ hp (he.symm.trans h.symm))
      · exact Or.inl h
    rcases hother with hq | hq
    · have hne : p.1 ≠ (R p).1 := hR p
      have hpF : 2 ≤ F p.1 := by
        apply square_fiber_two (fun k d ↦ z p.1 k d) false p.2
        simpa [z] using divided_step R t g p hp
      have hqF : 2 ≤ F (R p).1 := by
        apply square_fiber_two (fun k d ↦ z (R p).1 k d) false (R p).2
        have hraw : g (R (R p)) ≠ g (R (R (R p))) := by
          rw [htri p]
          exact hq
        simpa [z] using divided_step R t g (R p) hraw
      rw [hcount]
      exact two_terms_le_sum F hne hpF hqF
    · have hne : p.1 ≠ (R (R p)).1 := by
        have h := hR (R (R p))
        rw [htri p] at h
        exact fun he ↦ h he.symm
      have hpF : 2 ≤ F p.1 := by
        apply square_fiber_two (fun k d ↦ z p.1 k d) false p.2
        simpa [z] using divided_step R t g p hp
      have hqF : 2 ≤ F (R (R p)).1 := by
        apply square_fiber_two (fun k d ↦ z (R (R p)).1 k d) false (R (R p)).2
        have hraw : g (R (R (R p))) ≠ g (R (R (R (R p)))) := by
          rw [htri p]
          exact hq
        simpa [z] using divided_step R t g (R (R p)) hraw
      rw [hcount]
      exact two_terms_le_sum F hne hpF hqF
  · have hgR (p : I × Bool) : g p = g (R p) := by
      have h := Classical.not_not.mp (not_exists.mp hdiv (R.symm p))
      simpa using h
    have hcross := triangle_cross R hR h4 g hgR hg
    let D := univ.filter fun i ↦ g (i, false) ≠ g (i, true)
    obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by omega) hcross)
    have hrest : 1 ≤ (D.erase i).card := by
      rw [card_erase_of_mem hi]
      omega
    obtain ⟨j, hj⟩ := card_pos.mp hrest
    have hjD : j ∈ D := (mem_erase.mp hj).2
    have hij : i ≠ j := fun h ↦ (mem_erase.mp hj).1 h.symm
    have hiF : 2 ≤ F i := by
      apply square_fiber_two (fun k d ↦ z i k d) true false
      exact twin_step R t g hgR i (mem_filter.mp hi).2
    have hjF : 2 ≤ F j := by
      apply square_fiber_two (fun k d ↦ z j k d) true false
      exact twin_step R t g hgR j (mem_filter.mp hjD).2
    rw [hcount]
    exact two_terms_le_sum F hij hiF hjF

#print axioms RailBridge.triangle_cross
#print axioms RailBridge.squareCaps_four

end

end RailBridge
