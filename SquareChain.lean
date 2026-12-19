import SquarePorts
import RailRoutes

/-!
# One chain for each edge

The two outer marks keep the order at each end of the edge.
Each pair of consecutive squares uses two internal marks.
-/

namespace RailBridge.Subdivision

noncomputable section

variable {B : Type}

def chainLabel {n : ℕ} (p : (B × Fin n) × Bool) : B × Bool :=
  (p.1.1, p.2)

def chainEnd {n : ℕ} (hn : 2 ≤ n) (p : B × Bool) : (B × Fin n) × Bool :=
  ((p.1, if p.2 then ⟨n - 1, by omega⟩ else ⟨0, by omega⟩), p.2)

def chainCity {n : ℕ} (p : (B × Fin n) × Bool) : City B n :=
  (p.1.1, if p.2 then p.1.2.succ else p.1.2.castSucc)

private def chainSlots {n : ℕ} (hn : 2 ≤ n) :
    (B × Bool) ⊕ ((B × Fin (n - 1)) × Bool) ≃ (B × Fin n) × Bool where
  toFun
    | Sum.inl p => chainEnd hn p
    | Sum.inr ((b, s), false) => ((b, ⟨s.val, by omega⟩), true)
    | Sum.inr ((b, s), true) => ((b, ⟨s.val + 1, by omega⟩), false)
  invFun p :=
    if p.2 then
      if h : p.1.2.val + 1 = n then Sum.inl (p.1.1, true)
      else Sum.inr ((p.1.1, ⟨p.1.2.val, by
        have hp := p.1.2.isLt
        omega⟩), false)
    else
      if h : p.1.2.val = 0 then Sum.inl (p.1.1, false)
      else Sum.inr ((p.1.1, ⟨p.1.2.val - 1, by
        have hp := p.1.2.isLt
        omega⟩), true)
  left_inv := by
    intro p
    rcases p with p | ⟨⟨b, s⟩, bit⟩
    · rcases p with ⟨b, bit⟩
      cases bit
      · simp [chainEnd]
      · simp [chainEnd, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    · cases bit
      · simp
        omega
      · simp
  right_inv := by
    rintro ⟨⟨b, s⟩, bit⟩
    cases bit
    · by_cases hs : s.val = 0
      · simp [hs, chainEnd]
        apply Fin.ext
        exact hs.symm
      · simp [hs]
        apply Fin.ext
        exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hs)
    · by_cases hs : s.val + 1 = n
      · simp [hs, chainEnd]
        apply Fin.ext
        change n - 1 = s.val
        omega
      · simp [hs]

@[simp] private theorem chainSlots_inl {n : ℕ} (hn : 2 ≤ n) (p : B × Bool) :
    chainSlots hn (Sum.inl p) = chainEnd hn p := rfl

@[simp] private theorem chainSlots_inr_false {n : ℕ} (hn : 2 ≤ n)
    (b : B) (s : Fin (n - 1)) :
    chainSlots hn (Sum.inr ((b, s), false)) = ((b, ⟨s.val, by omega⟩), true) := rfl

@[simp] private theorem chainSlots_inr_true {n : ℕ} (hn : 2 ≤ n)
    (b : B) (s : Fin (n - 1)) :
    chainSlots hn (Sum.inr ((b, s), true)) = ((b, ⟨s.val + 1, by omega⟩), false) := rfl

@[simp] private theorem chainSlots_symm_end {n : ℕ} (hn : 2 ≤ n) (p : B × Bool) :
    (chainSlots hn).symm (chainEnd hn p) = Sum.inl p := by
  rw [← chainSlots_inl hn p, Equiv.symm_apply_apply]

@[simp] private theorem chainSlots_symm_false {n : ℕ} (hn : 2 ≤ n)
    (b : B) (s : Fin (n - 1)) :
    (chainSlots hn).symm ((b, ⟨s.val, by omega⟩), true) =
      Sum.inr ((b, s), false) := by
  rw [← chainSlots_inr_false hn b s, Equiv.symm_apply_apply]

@[simp] private theorem chainSlots_symm_true {n : ℕ} (hn : 2 ≤ n)
    (b : B) (s : Fin (n - 1)) :
    (chainSlots hn).symm ((b, ⟨s.val + 1, by omega⟩), false) =
      Sum.inr ((b, s), true) := by
  rw [← chainSlots_inr_true hn b s, Equiv.symm_apply_apply]

@[simp] private theorem chainSlots_symm_step_left {n : ℕ} (hn : 2 ≤ n)
    (b : B) (s : ℕ) (h : s + 1 < n) :
    (chainSlots hn).symm ((b, ⟨s, by omega⟩), true) =
      Sum.inr ((b, ⟨s, by omega⟩), false) := by
  apply (chainSlots hn).injective
  simp

@[simp] private theorem chainSlots_symm_step_right {n : ℕ} (hn : 2 ≤ n)
    (b : B) (s : ℕ) (h : s + 1 < n) :
    (chainSlots hn).symm ((b, ⟨s + 1, h⟩), false) =
      Sum.inr ((b, ⟨s, by omega⟩), true) := by
  apply (chainSlots hn).injective
  simp

private def chainIndexPerm {n : ℕ} (R : Equiv.Perm (B × Bool)) :
    Equiv.Perm ((B × Bool) ⊕ ((B × Fin (n - 1)) × Bool)) where
  toFun
    | Sum.inl p => Sum.inl (R p)
    | Sum.inr (p, bit) => Sum.inr (p, !bit)
  invFun
    | Sum.inl p => Sum.inl (R.symm p)
    | Sum.inr (p, bit) => Sum.inr (p, !bit)
  left_inv := by
    intro p
    rcases p with p | ⟨p, bit⟩
    · simp
    · cases bit <;> rfl
  right_inv := by
    intro p
    rcases p with p | ⟨p, bit⟩
    · simp
    · cases bit <;> rfl

@[simp] private theorem chainIndexPerm_inl {n : ℕ} (R : Equiv.Perm (B × Bool))
    (p : B × Bool) : chainIndexPerm (n := n) R (Sum.inl p) = Sum.inl (R p) := rfl

@[simp] private theorem chainIndexPerm_inr {n : ℕ} (R : Equiv.Perm (B × Bool))
    (p : B × Fin (n - 1)) (bit : Bool) :
    chainIndexPerm R (Sum.inr (p, bit)) = Sum.inr (p, !bit) := rfl

def chainPerm {n : ℕ} (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool)) :
    Equiv.Perm ((B × Fin n) × Bool) :=
  (chainSlots hn).permCongr (chainIndexPerm R)

@[simp] theorem chainPerm_end {n : ℕ} (hn : 2 ≤ n)
    (R : Equiv.Perm (B × Bool)) (p : B × Bool) :
    chainPerm hn R (chainEnd hn p) = chainEnd hn (R p) := by
  change chainPerm hn R (chainSlots hn (Sum.inl p)) = _
  simp [chainPerm, Equiv.permCongr_apply]

theorem chainPerm_step {n : ℕ} (hn : 2 ≤ n)
    (R : Equiv.Perm (B × Bool)) (b : B) (s : ℕ) (h : s + 1 < n) :
    chainPerm hn R ((b, ⟨s, by omega⟩), true) = ((b, ⟨s + 1, h⟩), false) ∧
    chainPerm hn R ((b, ⟨s + 1, h⟩), false) = ((b, ⟨s, by omega⟩), true) := by
  constructor
  · change chainSlots hn (chainIndexPerm R
        ((chainSlots hn).symm ((b, ⟨s, by omega⟩), true))) = _
    rw [chainSlots_symm_step_left hn b s h, chainIndexPerm_inr]
    simp
  · change chainSlots hn (chainIndexPerm R
        ((chainSlots hn).symm ((b, ⟨s + 1, h⟩), false))) = _
    rw [chainSlots_symm_step_right hn b s h, chainIndexPerm_inr]
    simp

@[simp] theorem chainLabel_end {n : ℕ} (hn : 2 ≤ n) (p : B × Bool) :
    chainLabel (chainEnd hn p) = p := by
  rcases p with ⟨b, bit⟩
  cases bit <;> rfl

@[simp] theorem chainCity_end {n : ℕ} (hn : 2 ≤ n) (p : B × Bool) :
    chainCity (chainEnd hn p) = tip n p := by
  rcases p with ⟨b, bit⟩
  cases bit
  · rfl
  · simp [chainCity, chainEnd, tip]
    apply Fin.ext
    change n - 1 + 1 = n
    omega

theorem chainCity_surjective {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (chainCity : (B × Fin n) × Bool → City B n) := by
  rintro ⟨b, t⟩
  by_cases ht : t.val = 0
  · refine ⟨((b, ⟨0, by omega⟩), false), ?_⟩
    simp [chainCity, ht]
    apply Fin.ext
    exact ht.symm
  · refine ⟨((b, ⟨t.val - 1, by omega⟩), true), ?_⟩
    simp [chainCity]
    apply Fin.ext
    change t.val - 1 + 1 = t.val
    omega

theorem chainMark_cases {n : ℕ} (hn : 2 ≤ n) (p : (B × Fin n) × Bool) :
    (∃ z, p = chainEnd hn z) ∨
    ∃ b s, ∃ hs : s + 1 < n,
      p = ((b, ⟨s, by omega⟩), true) ∨ p = ((b, ⟨s + 1, hs⟩), false) := by
  obtain ⟨q, rfl⟩ := (chainSlots hn).surjective p
  rcases q with z | ⟨⟨b, s⟩, bit⟩
  · exact .inl ⟨z, rfl⟩
  right
  refine ⟨b, s.val, by omega, ?_⟩
  cases bit
  · exact .inl rfl
  · exact .inr rfl

theorem chainPerm_separated {n : ℕ} (hn : 2 ≤ n)
    (R : Equiv.Perm (B × Bool)) (hR : ∀ p, p.1 ≠ (R p).1) :
    let a := chainPerm hn R
    (∀ p, p.1 ≠ (a p).1) ∧
    (∀ p, a (a p) = p ∨ a (a (twin p)) = twin p) := by
  let a := chainPerm hn R
  constructor
  · intro p
    obtain ⟨q, rfl⟩ := (chainSlots hn).surjective p
    rcases q with q | ⟨⟨b, s⟩, bit⟩
    · intro h
      have h' : (chainEnd hn q).1 = (chainEnd hn (R q)).1 := by simpa [a] using h
      exact hR q (congrArg (fun z : B × Fin n ↦ z.1) h')
    · cases bit <;> simp [a, chainPerm, Equiv.permCongr_apply]
  · intro p
    obtain ⟨q, rfl⟩ := (chainSlots hn).surjective p
    rcases q with ⟨b, bit⟩ | ⟨⟨b, s⟩, bit⟩
    · right
      cases bit
      · have hs := chainPerm_step hn R b 0 (by omega)
        simpa [a, twin, chainEnd] using (congrArg a hs.1).trans hs.2
      · have hs := chainPerm_step hn R b (n - 2) (by omega)
        have he : twin (chainEnd hn (b, true)) =
            ((b, ⟨n - 2 + 1, by omega⟩), false) := by
          simp [twin, chainEnd]
          omega
        rw [chainSlots_inl, he]
        exact (congrArg a hs.2).trans hs.1
    · left
      cases bit <;> simp [a, chainPerm, Equiv.permCongr_apply]

theorem chainPerm_properties {n : ℕ} (hn : 2 ≤ n)
    (R : Equiv.Perm (B × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) :
    let a := chainPerm hn R
    (∀ p, p.1 ≠ (a p).1) ∧
    (∀ p, a (a p) = p ∨ a (a (a p)) = p) ∧
    (∀ p, a (a p) = p ∨ a (a (twin p)) = twin p) ∧
    (∀ p, a (a p) = p → chainLabel (a p) = twin (chainLabel p)) ∧
    (∀ p, a (a (chainEnd hn p)) ≠ chainEnd hn p) ∧
    (∀ p, a (a p) ≠ p → chainEnd hn (chainLabel p) = p) ∧
    (∀ p, a (a p) = p → chainCity (a p) = chainCity p) := by
  let a := chainPerm hn R
  have hi (p) : a (a (chainEnd hn p)) ≠ chainEnd hn p := by
    intro h
    have he := congrArg chainLabel (congrArg a h)
    apply hR p
    simpa only [a, chainPerm_end, chainLabel_end, htri] using congrArg Prod.fst he
  have hd (b : B) (s : Fin (n - 1)) (bit : Bool) :
      let p := chainSlots hn (Sum.inr ((b, s), bit))
      a (a p) = p := by
    cases bit <;> simp [a, chainPerm, Equiv.permCongr_apply]
  obtain ⟨hne, hs⟩ := chainPerm_separated hn R hR
  refine ⟨hne, ?_, hs, ?_, hi, ?_, ?_⟩
  · intro p
    obtain ⟨q, rfl⟩ := (chainSlots hn).surjective p
    rcases q with q | ⟨⟨b, s⟩, bit⟩
    · right
      simp only [a, chainSlots_inl, chainPerm_end, htri]
    · exact .inl (hd b s bit)
  · intro p hp
    obtain ⟨q, rfl⟩ := (chainSlots hn).surjective p
    rcases q with q | ⟨⟨b, s⟩, bit⟩
    · exact (hi q hp).elim
    · cases bit <;> simp [a, chainPerm, Equiv.permCongr_apply, chainLabel, twin]
  · intro p hp
    obtain ⟨q, rfl⟩ := (chainSlots hn).surjective p
    rcases q with q | ⟨⟨b, s⟩, bit⟩
    · simp
    · exact (hp (hd b s bit)).elim
  · intro p hp
    obtain ⟨q, rfl⟩ := (chainSlots hn).surjective p
    rcases q with q | ⟨⟨b, s⟩, bit⟩
    · exact (hi q hp).elim
    · cases bit <;> simp [a, chainPerm, Equiv.permCongr_apply, chainCity]

#print axioms chainPerm_properties
#print axioms chainCity_surjective

end

end RailBridge.Subdivision
