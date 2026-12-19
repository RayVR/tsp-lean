import RailWalkCover

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem path_intervals {l : I → ℕ} (a : ∀ i, Fin (l i) → ℕ)
    (hcut : ∀ g : ∀ i, Fin (l i + 1) → Bool,
      (∃ i, ∃ s : Fin (l i), g i s.castSucc ≠ g i s.succ) →
      (∀ i, g i 0 = false ∧ g i (Fin.last (l i)) = false) →
      2 ≤ (∑ i, ∑ s : Fin (l i),
        if g i s.castSucc ≠ g i s.succ then a i s else 0) ∧
      Even (∑ i, ∑ s : Fin (l i),
        if g i s.castSucc ≠ g i s.succ then a i s else 0)) :
    ∀ i s t, s ≠ t → 2 ≤ a i s + a i t ∧ Even (a i s + a i t) := by
  intro i s t hst
  let g := fun j (u : Fin (l j + 1)) =>
    decide (j = i ∧ min s.val t.val < u.val ∧ u.val ≤ max s.val t.val)
  have hc (u : Fin (l i)) : g i u.castSucc ≠ g i u.succ ↔ u = s ∨ u = t := by
    simp only [g, Fin.coe_castSucc, Fin.val_succ, ne_eq, decide_eq_decide, eq_iff_iff]
    simp only [true_and, Fin.ext_iff, min_def, max_def] at hst ⊢
    split <;> omega
  have hh := hcut g ⟨i, s, (hc s).mpr (.inl rfl)⟩ (by
    intro j
    by_cases h : j = i
    · subst j
      simp [g, max_lt s.isLt t.isLt]
    simp [g, h])
  have hu : (∑ j, ∑ u : Fin (l j),
      if g j u.castSucc ≠ g j u.succ then a j u else 0) = a i s + a i t := by
    rw [Fintype.sum_eq_single i]
    · simp_rw [hc]
      rw [← sum_filter]
      have hf : (univ.filter fun u => u = s ∨ u = t) = {s, t} := by ext; simp
      rw [hf]
      simp [hst]
    · intro j hj
      simp [g, hj]
  rwa [hu] at hh

theorem interval_rail_cuts (R : Equiv.Perm (I × Bool))
    (a : I → Fin n → ℕ)
    (hcut : ∀ g : City I n → Bool, PathSubtour.Nonconstant g →
      (∀ p, g (tip n p) = g (tip n (R p))) →
      2 ≤ (∑ i, ∑ s : Fin n,
        if g (i, s.castSucc) ≠ g (i, s.succ) then a i s else 0) ∧
      Even (∑ i, ∑ s : Fin n,
        if g (i, s.castSucc) ≠ g (i, s.succ) then a i s else 0)) :
    ∀ i s t, s ≠ t → 2 ≤ a i s + a i t ∧ Even (a i s + a i t) := by
  apply path_intervals (l := fun _ => n) a
  rintro g ⟨i,s,hs⟩ he
  let z := fun u : City I n => g u.1 u.2
  have hz (p : I × Bool) : z (tip n p) = false := by
    obtain ⟨j,b⟩ := p
    cases b
    · exact (he j).1
    exact (he j).2
  exact hcut z ⟨(i,s.castSucc), (i,s.succ), hs⟩ (fun p => (hz p).trans (hz _).symm)

theorem rail_cuts_of_cut_test (R : Equiv.Perm (I × Bool))
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (a : I → Fin n → ℕ)
    (hcut : ∀ g : City I n → Bool, PathSubtour.Nonconstant g →
      (∀ p, g (tip n p) = g (tip n (R p))) →
      2 ≤ (∑ i, ∑ s : Fin n,
        if g (i, s.castSucc) ≠ g (i, s.succ) then a i s else 0) ∧
      Even (∑ i, ∑ s : Fin n,
        if g (i, s.castSucc) ≠ g (i, s.succ) then a i s else 0)) :
    RailCuts R a := by
  classical
  constructor
  · intro i s t hst
    have hc := interval_rail_cuts R a hcut i s t hst
    refine ⟨hc.1, ?_⟩
    rcases hc.2 with ⟨k, hk⟩
    omega
  · intro p s
    let u : I → Fin n := fun _ => s
    let g : City I n → Bool := fun x => decide (Same R p (endOf u x))
    have hnotboth (i : I) :
        ¬ (Same R p (i, false) ∧ Same R p (i, true)) := by
      rintro ⟨hf, ht⟩
      have h := same_trans htri (same_symm htri hf) ht
      have he := same_fst hR htri h rfl
      simpa using congrArg Prod.snd he
    have hex (i : I) :
        (Same R p (i, false) ∨ Same R p (i, true)) ↔
          i = p.1 ∨ i = (R p).1 ∨ i = (R (R p)).1 := by
      constructor
      · rintro (h | h) <;> rcases h with h | h | h
        all_goals first | exact Or.inl (congrArg Prod.fst h).symm |
          exact Or.inr (Or.inl (congrArg Prod.fst h).symm) |
          exact Or.inr (Or.inr (congrArg Prod.fst h).symm)
      · rintro (h | h | h)
        · have hp : p = (i, p.2) := by ext <;> simp [h]
          cases hp2 : p.2
          · left
            exact Or.inl (by simpa [hp2] using hp)
          · right
            exact Or.inl (by simpa [hp2] using hp)
        · have hp : R p = (i, (R p).2) := by ext <;> simp [h]
          cases hp2 : (R p).2
          · left
            exact Or.inr (Or.inl (by simpa [hp2] using hp))
          · right
            exact Or.inr (Or.inl (by simpa [hp2] using hp))
        · have hp : R (R p) = (i, (R (R p)).2) := by ext <;> simp [h]
          cases hp2 : (R (R p)).2
          · left
            exact Or.inr (Or.inr (by simpa [hp2] using hp))
          · right
            exact Or.inr (Or.inr (by simpa [hp2] using hp))
    have hmark (i : I) :
        decide (Same R p (i, false)) ≠ decide (Same R p (i, true)) ↔
          i = p.1 ∨ i = (R p).1 ∨ i = (R (R p)).1 := by
      by_cases hf : Same R p (i, false) <;>
        by_cases ht : Same R p (i, true)
      · exact False.elim (hnotboth i ⟨hf, ht⟩)
      · simp [hf, ht, (hex i).mp (Or.inl hf)]
      · simp [hf, ht, (hex i).mp (Or.inr ht)]
      · have hn : ¬ (i = p.1 ∨ i = (R p).1 ∨ i = (R (R p)).1) := by
          exact fun h => (hex i).mpr h |>.elim hf ht
        simp [hf, ht, hn]
    have hg : PathSubtour.Nonconstant g := by
      let q : I × Bool := (p.1, !p.2)
      have hq : ¬ Same R p q := by
        intro h
        have he := same_fst hR htri h rfl
        simpa [q] using congrArg Prod.snd he
      refine ⟨tip n p, tip n q, ?_⟩
      dsimp only [g]
      simp only [endOf_tip]
      have hpp : Same R p p := Or.inl rfl
      rw [show decide (Same R p p) = true by simp [hpp]]
      rw [show decide (Same R p q) = false by simp [hq]]
      decide
    have hcap : ∀ q, g (tip n q) = g (tip n (R q)) := by
      intro q
      simp only [g, endOf_tip]
      apply decide_eq_decide.mpr
      constructor
      · exact fun h => same_trans htri h (Or.inr (Or.inl rfl))
      · exact fun h => same_trans htri h (Or.inr (Or.inr (htri q)))
    have heq :
        (∑ i, ∑ t : Fin n,
          if g (i, t.castSucc) ≠ g (i, t.succ) then a i t else 0) =
          a p.1 s + a (R p).1 s + a (R (R p)).1 s := by
      have hstep (i : I) (t : Fin n) :
          (if g (i, t.castSucc) ≠ g (i, t.succ) then a i t else 0) =
            if t = s ∧
              (i = p.1 ∨ i = (R p).1 ∨ i = (R (R p)).1) then a i t else 0 := by
        dsimp only [g, u, endOf]
        by_cases hts : t = s
        · subst t
          have hs : s.val < s.val + 1 := by omega
          simp only [Fin.coe_castSucc, Fin.val_succ, lt_self_iff_false, decide_false,
            decide_eq_true_eq, hs, decide_true, true_and, hmark]
        · have hs' : decide (s.val < t.val + 1) = decide (s.val < t.val) := by
            apply decide_eq_decide.mpr
            omega
          simp [hts, hs']
      simp_rw [hstep]
      have hinner (i : I) :
          (∑ t : Fin n, if t = s ∧
              (i = p.1 ∨ i = (R p).1 ∨ i = (R (R p)).1) then a i t else 0) =
            if i = p.1 ∨ i = (R p).1 ∨ i = (R (R p)).1 then a i s else 0 := by
        by_cases hi : i = p.1 ∨ i = (R p).1 ∨ i = (R (R p)).1
        · simp [hi]
        · simp [hi]
      simp_rw [hinner]
      have hpR : p.1 ≠ (R p).1 := hR p
      have hR2 : (R p).1 ≠ (R (R p)).1 := hR (R p)
      have hpR2 : p.1 ≠ (R (R p)).1 := by
        intro h
        exact hR (R (R p)) (by rw [htri]; exact h.symm)
      let T : Finset I := {p.1, (R p).1, (R (R p)).1}
      have hmem (i : I) :
          (i = p.1 ∨ i = (R p).1 ∨ i = (R (R p)).1) ↔ i ∈ T := by
        simp [T, eq_comm]
      simp_rw [hmem]
      calc
        (∑ i, if i ∈ T then a i s else 0) = ∑ i ∈ T, a i s := by
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp
        _ = a p.1 s + a (R p).1 s + a (R (R p)).1 s := by
          simp [T, hpR, hpR2, hR2, Nat.add_assoc]
    have hc := (hcut g hg hcap).2
    rw [heq] at hc
    rcases hc with ⟨k, hk⟩
    omega

#print axioms rail_cuts_of_cut_test

end

end RailBridge.Subdivision
