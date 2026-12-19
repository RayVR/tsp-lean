import RationalSplitCover

/-!
# A cubic graph on the incidence pairs of a rotation

Each port has one edge to its twin and two edges along its orbit.
The cut hypothesis on the labels gives a perfect matching cover on the ports.
-/

namespace RailBridge

open Finset

noncomputable section

variable {B : Type} [Fintype B] [DecidableEq B]

def rotationSlots (R : Equiv.Perm (B × Bool)) :
    ((B × Bool) × Fin 3) ≃ ((B ⊕ (B × Bool)) × Bool) where
  toFun q :=
    if q.2 = 0 then (Sum.inl q.1.1, q.1.2)
    else if q.2 = 1 then (Sum.inr (R q.1), false)
    else (Sum.inr (R (R q.1)), true)
  invFun p := match p with
    | (Sum.inl b, e) => ((b, e), 0)
    | (Sum.inr q, false) => (R.symm q, 1)
    | (Sum.inr q, true) => (R.symm (R.symm q), 2)
  left_inv q := by
    obtain ⟨q, k⟩ := q
    fin_cases k <;> simp
  right_inv p := by
    rcases p with ⟨b | q, e⟩
    · simp
    · cases e <;> simp

def cubicRotation (R : Equiv.Perm (B × Bool)) :
    Equiv.Perm ((B ⊕ (B × Bool)) × Bool) where
  toFun p := match p with
    | (Sum.inl b, e) => (Sum.inr (R (b, e)), false)
    | (Sum.inr q, false) => (Sum.inr (R q), true)
    | (Sum.inr q, true) =>
        let z := R.symm (R.symm q)
        (Sum.inl z.1, z.2)
  invFun p := match p with
    | (Sum.inl b, e) => (Sum.inr (R (R (b, e))), true)
    | (Sum.inr q, false) =>
        let z := R.symm q
        (Sum.inl z.1, z.2)
    | (Sum.inr q, true) => (Sum.inr (R.symm q), false)
  left_inv p := by
    rcases p with ⟨b | q, e⟩
    · simp
    · cases e <;> simp
  right_inv p := by
    rcases p with ⟨b | q, e⟩
    · simp
    · cases e <;> simp

omit [Fintype B] [DecidableEq B] in
@[simp] theorem cubicRotation_phase_zero (R : Equiv.Perm (B × Bool)) (q : B × Bool) :
    cubicRotation R (rotationSlots R (q, 0)) = rotationSlots R (q, 1) := by
  simp [cubicRotation, rotationSlots]

omit [Fintype B] [DecidableEq B] in
@[simp] theorem cubicRotation_phase_one (R : Equiv.Perm (B × Bool)) (q : B × Bool) :
    cubicRotation R (rotationSlots R (q, 1)) = rotationSlots R (q, 2) := by
  simp [cubicRotation, rotationSlots]

omit [Fintype B] [DecidableEq B] in
@[simp] theorem cubicRotation_phase_two (R : Equiv.Perm (B × Bool)) (q : B × Bool) :
    cubicRotation R (rotationSlots R (q, 2)) = rotationSlots R (q, 0) := by
  simp [cubicRotation, rotationSlots]

theorem cubicRotation_cover (R : Equiv.Perm (B × Bool))
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : B → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card) :
    ∃ k : ℕ, 0 < k ∧ Subdivision.Cover (cubicRotation R) k := by
  classical
  let C := cubicRotation R
  have hC (p : (B ⊕ (B × Bool)) × Bool) : p.1 ≠ (C p).1 := by
    rcases p with ⟨b | q, e⟩
    · simp [C, cubicRotation]
    · cases e
      · simp only [C, cubicRotation]
        exact Sum.inr_injective.ne (fun h => hR q (congrArg Prod.fst h))
      · simp [C, cubicRotation]
  have hCtri (p : (B ⊕ (B × Bool)) × Bool) : C (C (C p)) = p := by
    obtain ⟨⟨q, k⟩, rfl⟩ := (rotationSlots R).surjective p
    fin_cases k <;> simp [C]
  have hC4 : ∀ g : (B ⊕ (B × Bool)) → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : (B ⊕ (B × Bool)) × Bool =>
        g p.1 ≠ g (C p).1).card := by
    intro g hg
    let F : B → Bool := fun b => g (Sum.inl b)
    let bad : Finset (B × Bool) := univ.filter fun q =>
      ¬ (g (Sum.inl q.1) = g (Sum.inr (R q)) ∧
        g (Sum.inr (R q)) = g (Sum.inr (R (R q))))
    have hgood (q : B × Bool) (hq : q ∉ bad) :
        g (Sum.inl q.1) = g (Sum.inr (R q)) ∧
          g (Sum.inr (R q)) = g (Sum.inr (R (R q))) := by
      simpa [bad] using hq
    have hbad : 2 ≤ bad.card := by
      by_contra hn
      have hbad_one : bad.card ≤ 1 := by omega
      let T : Finset (B × Bool) := univ.filter fun q => F q.1 ≠ F (R q).1
      let badPre : Finset (B × Bool) := bad.image R.symm
      have hTsub : T ⊆ bad ∪ badPre := by
        intro q hq
        by_cases hqb : q ∈ bad
        · exact mem_union_left _ hqb
        by_cases hRqb : R q ∈ bad
        · apply mem_union_right
          exact mem_image.mpr ⟨R q, hRqb, by simp [badPre]⟩
        · exfalso
          have hqg := hgood q hqb
          have hRqg := hgood (R q) hRqb
          have heq : F q.1 = F (R q).1 := by
            dsimp only [F]
            exact hqg.1.trans (hqg.2.trans hRqg.1.symm)
          exact (mem_filter.mp hq).2 heq
      have hTcard : T.card ≤ 2 := by
        calc
          T.card ≤ (bad ∪ badPre).card := card_le_card hTsub
          _ ≤ bad.card + badPre.card := card_union_le _ _
          _ ≤ 2 := by
            have hp : badPre.card ≤ bad.card := card_image_le
            omega
      have hFconst : ∀ b c, F b = F c := by
        intro b c
        by_contra hbc
        have hfour := h4 F ⟨b, c, hbc⟩
        change 4 ≤ T.card at hfour
        omega
      haveI : Nonempty B := by
        obtain ⟨e, _e', _⟩ := hg
        rcases e with b | q
        · exact ⟨b⟩
        · exact ⟨q.1⟩
      let b₀ : B := Classical.arbitrary B
      have hinr (p : B × Bool) : g (Sum.inr p) = F b₀ := by
        let q := R.symm p
        by_cases hq : q ∈ bad
        · let q' := R.symm q
          have hne : q' ≠ q := by
            intro he
            have he' : q = R q := by
              calc
                q = R q' := by simp [q']
                _ = R q := congrArg R he
            exact hR q (congrArg Prod.fst he')
          have hq' : q' ∉ bad := by
            intro hmem
            exact hne (card_le_one.mp hbad_one q' hmem q hq)
          have hgq := hgood q' hq'
          have hpq : R (R q') = p := by simp [q', q]
          rw [← hpq]
          exact hgq.2.symm.trans (hgq.1.symm.trans (hFconst q'.1 b₀))
        · have hgq := hgood q hq
          have hpq : R q = p := by simp [q]
          rw [← hpq]
          exact hgq.1.symm.trans (hFconst q.1 b₀)
      have hall (e : B ⊕ (B × Bool)) : g e = F b₀ := by
        rcases e with b | p
        · exact hFconst b b₀
        · exact hinr p
      obtain ⟨e, e', he⟩ := hg
      exact he ((hall e).trans (hall e').symm)
    let change : ((B ⊕ (B × Bool)) × Bool) → ℕ := fun p =>
      if g p.1 ≠ g (C p).1 then 1 else 0
    have hbool (x y z : Bool) :
        (if x ≠ y then 1 else 0) + (if y ≠ z then 1 else 0) +
            (if z ≠ x then 1 else 0) =
          if ¬ (x = y ∧ y = z) then 2 else 0 := by
      cases x <;> cases y <;> cases z <;> decide
    have hlocal (q : B × Bool) :
        change (rotationSlots R (q, 0)) + change (rotationSlots R (q, 1)) +
            change (rotationSlots R (q, 2)) = if q ∈ bad then 2 else 0 := by
      dsimp only [change]
      simp only [cubicRotation_phase_zero, cubicRotation_phase_one,
        cubicRotation_phase_two, C]
      simpa [rotationSlots, bad] using hbool
        (g (Sum.inl q.1)) (g (Sum.inr (R q))) (g (Sum.inr (R (R q))))
    have hcount :
        (univ.filter fun p : (B ⊕ (B × Bool)) × Bool =>
          g p.1 ≠ g (C p).1).card = 2 * bad.card := by
      have he : (∑ p, change p) =
          (univ.filter fun p : (B ⊕ (B × Bool)) × Bool =>
            g p.1 ≠ g (C p).1).card := by
        simpa [change] using sum_boole (α := ℕ)
          (fun p : (B ⊕ (B × Bool)) × Bool => g p.1 ≠ g (C p).1) univ
      rw [← he, ← Equiv.sum_comp (rotationSlots R) change, Fintype.sum_prod_type]
      calc
        (∑ q, ∑ k : Fin 3, change (rotationSlots R (q, k))) =
            ∑ q, (change (rotationSlots R (q, 0)) + change (rotationSlots R (q, 1)) +
              change (rotationSlots R (q, 2))) := by
                apply sum_congr rfl
                intro q _
                rw [Fin.sum_univ_three]
        _ = ∑ q, if q ∈ bad then 2 else 0 := sum_congr rfl fun q _ => hlocal q
        _ = 2 * bad.card := by simp [← sum_filter, Nat.mul_comm]
    rw [hcount]
    omega
  exact Subdivision.exists_matching_cover C hC hC4 hCtri

#print axioms cubicRotation_cover

end

end RailBridge
