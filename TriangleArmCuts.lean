import TrianglePatterns

/-!
# Omitted steps at the ends of a rail

Replace each cap triangle by three arms. A rail and its two arms can have
at most one gap. A gap forces even counts on this rail. The rails with
no gap connect the triangles that have a positive arm count.
-/

namespace RailBridge.Subdivision

open Finset

variable {I : Type} [DecidableEq I] {R : Equiv.Perm (I × Bool)}

/-- One of the three counts can vanish. Two zeros would isolate a port
or a complete rail. -/
private theorem rail_gap (hR : ∀ p, p.1 ≠ (R p).1)
    (a : I → ℕ) (b : I × Bool → ℕ)
    (hc : ∀ g : I × Bool → Bool,
      (∀ i, 0 < a i → g (i, false) = g (i, true)) →
      (∀ p, 0 < b p → g p = g (R p)) → ∀ p q, g p = g q) :
    let z := fun p => b p + b (R.symm p)
    ∀ p, z p = 0 → 0 < a p.1 ∧ 0 < z (twin p) := by
  intro z p hp
  have away (q) (hq : 0 < b q) (r) (hr : z r = 0) : q ≠ r ∧ R q ≠ r := by
    constructor
    · rintro rfl
      unfold z at hr
      omega
    rintro rfl
    simp only [z, R.symm_apply_apply] at hr
    omega
  constructor
  · by_contra ha
    have h := hc (fun q => decide (q = p)) (by
      intro i hi
      have hne : i ≠ p.1 := fun e => ha (e ▸ hi)
      simp [show (i,false) ≠ p from fun e => hne (congrArg Prod.fst e),
        show (i,true) ≠ p from fun e => hne (congrArg Prod.fst e)])
      (fun q hq => by simp [(away q hq p hp).1, (away q hq p hp).2]) p (twin p)
    simp [twin_ne] at h
  by_contra ht
  have hz (q : I × Bool) (hq : q.1 = p.1) : z q = 0 := by
    have hor : q = p ∨ q = twin p := by
      rcases p with ⟨i, s⟩
      rcases q with ⟨j, t⟩
      change j = i at hq
      subst j
      cases s <;> cases t <;> simp [twin]
    rcases hor with rfl | rfl
    · exact hp
    exact Nat.eq_zero_of_not_pos ht
  have h := hc (fun q => decide (q.1 = p.1)) (fun _ _ => rfl) (by
    intro q hq
    have e : q.1 ≠ p.1 := fun he => (away q hq q (hz q he)).1 rfl
    have f : (R q).1 ≠ p.1 := fun hf => (away q hq (R q) (hz _ hf)).2 rfl
    simp [e, f]) p (R p)
  simp [(hR p).symm] at h

variable [Fintype I]

/-- Record one pattern and the costs of its possible gaps.
The first zero count refers to the rail, the other two to its arms. -/
theorem pattern_of_arm_counts (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (a : I → ℕ) (b : I × Bool → ℕ)
    (he : ∀ p, Even (a p.1 + b p + b (R.symm p)))
    (hc : ∀ g : I × Bool → Bool,
      (∀ i, 0 < a i → g (i, false) = g (i, true)) →
      (∀ p, 0 < b p → g p = g (R p)) → ∀ p q, g p = g q) :
    let z := fun p => b p + b (R.symm p)
    ∃ D A F, TrianglePattern R D A F ∧ (∀ i, i ∈ D ↔ Even (a i)) ∧
      (∀ p, p ∉ A → z p = 0) ∧
      (∀ i, (if a i = 0 then 1 else 0) + (if z (i,false) = 0 then 1 else 0) +
        (if z (i,true) = 0 then 1 else 0) + (if i ∈ F then 1 else 0) ≤
        if i ∈ D then 1 else 0) := by
  intro z
  have gap : ∀ p, z p = 0 → 0 < a p.1 ∧ 0 < z (twin p) := rail_gap hR a b hc
  let D := univ.filter fun i => Even (a i)
  let A := univ.filter fun p => 0 < z p ∨ 0 < z (R p) ∨ 0 < z (R (R p))
  let F := univ.filter fun i =>
    i ∈ D ∧ 0 < a i ∧ 0 < z (i,false) ∧ 0 < z (i,true)
  have hd (i) : i ∈ D ↔ Even (a i) := by simp [D]
  have ha (p) (hp : 0 < z p) : p ∈ A := by simp [A, hp]
  have ho (p : I × Bool) (hp : p.1 ∉ D) : 0 < z p := by
    rw [hd] at hp
    have hh := he p
    rw [Nat.add_assoc, Nat.even_add] at hh
    by_contra! hn
    exact hp (hh.mpr (by rw [show b p + b (R.symm p) = 0 from Nat.eq_zero_of_le_zero hn]
                         exact Even.zero))
  refine ⟨D, A, F, ?_, hd, fun p hp => by
    exact Nat.eq_zero_of_not_pos (fun h => hp (ha p h)), ?_⟩
  · constructor
    · intro p
      have hr : R.symm p = R (R p) := R.injective (by rw [R.apply_symm_apply, htri])
      have ht : Even (a p.1 + a (R p).1 + a (R (R p)).1) := by
        have h0 := he p
        have h1 := he (R p)
        have h2 := he (R (R p))
        simp only [hr, R.symm_apply_apply, Nat.even_iff] at h0 h1 h2 ⊢
        omega
      rw [Nat.even_add, Nat.even_add] at ht
      simp only [Hits, hd]
      split_ifs <;> first | decide | tauto
    · intro p
      simp only [A, mem_filter, mem_univ, true_and, htri]
      tauto
    · intro i
      by_cases ha0 : z (i,false) = 0
      · exact Or.inr (ha _ (gap _ ha0).2)
      exact Or.inl (ha _ (Nat.pos_of_ne_zero ha0))
    · exact fun i hi => ⟨ha _ (ho (i,false) hi), ha _ (ho (i,true) hi)⟩
    · intro i hi
      have h := (mem_filter.mp hi).2
      exact ⟨h.1, ha _ h.2.2.1, ha _ h.2.2.2⟩
    · intro g hg hf
      let u := fun p => if z p = 0 then g (twin p) else g p
      have global := hc u (by
        intro i hi
        by_cases hl : z (i,false) = 0
        · have hr : 0 < z (i,true) := (gap _ hl).2
          simp [u, hl, hr.ne', twin]
        by_cases hr : z (i,true) = 0
        · simp [u, hl, hr, twin]
        simp only [u, if_neg hl, if_neg hr]
        apply hf
        by_cases h : i ∈ D
        · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h, hi,
            Nat.pos_of_ne_zero hl, Nat.pos_of_ne_zero hr⟩)
        exact Or.inl h) (by
          intro p hp
          have h0 : z p ≠ 0 := by unfold z; omega
          have h1 : z (R p) ≠ 0 := by simp only [z, R.symm_apply_apply]; omega
          simp only [u, if_neg h0, if_neg h1, hg p])
      have same (p) (hp : p ∈ A) : g p = u p := by
        rcases (mem_filter.mp hp).2 with h | h | h
        · simp [u, h.ne']
        · rw [hg p, global p (R p)]
          simp [u, h.ne']
        rw [hg p, hg (R p), global p (R (R p))]
        simp [u, h.ne']
      exact fun p hp q hq => (same _ hp).trans ((global _ _).trans (same _ hq).symm)
  intro i
  have h0 : z (i,false) = 0 → 0 < a i ∧ 0 < z (i,true) := gap (i,false)
  have h1 : z (i,true) = 0 → 0 < a i := fun h => (gap (i,true) h).1
  by_cases h : i ∈ D
  · simp only [F, mem_filter, mem_univ, h, true_and, ↓reduceIte]
    split_ifs <;> omega
  have ha0 : a i ≠ 0 := fun e => h ((hd _).mpr (by rw [e]; exact Even.zero))
  simp [F, h, ha0, (ho (i,false) h).ne', (ho (i,true) h).ne']

#print axioms pattern_of_arm_counts

end RailBridge.Subdivision
