import StretchRails

/-!
Boundary counts give a cyclic coordinate map for two-rail instances.
-/

namespace RingGap

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each two-rail instance has a cyclic coordinate map with fixed ends. -/
theorem exists_equiv (h L : ℕ) (hh : 3 ≤ h)
    (l : V → Fin 3) (p : V → ℕ)
    (s t : V) (hs : p s = 0) (ht : p t = h)
    (hp : ∀ v, p v ≤ h)
    (hempty : ∀ v, l v = 2 → p v = 0 ∨ p v = h)
    (hu : StretchRails.InteriorUnique h l p)
    (hleft : (univ.filter fun v ↦ p v = 0).card = 2 * L + 1)
    (hright : (univ.filter fun v ↦ p v = h).card = 2 * L + 1)
    (hcard : Fintype.card V = 2 * (h + 2 * L)) :
    let H := h + 2 * L
    ∃ g : V ≃ Fin (2 * H),
      (g s).val = 0 ∧
      (g t).val = H ∧
      (∀ v, p v = 0 → (g v).val ≤ L ∨ 2 * H ≤ (g v).val + L) ∧
      (∀ v, p v = h → h + L ≤ (g v).val ∧ (g v).val ≤ H + L) ∧
      (∀ v, 0 < p v → p v < h →
        (l v = 0 ∧ (g v).val = p v + L) ∨
        (l v = 1 ∧ (g v).val + (p v + L) = 2 * H)) := by
  classical
  intro H
  have hH : H = h + 2 * L := rfl
  let A : Finset V := univ.filter fun v ↦ p v = 0
  let B : Finset V := univ.filter fun v ↦ p v = h
  have hAcard : Fintype.card ↑A = Fintype.card (Fin (2 * L + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_fin]
    simpa only [A] using hleft
  have hBcard : Fintype.card ↑B = Fintype.card (Fin (2 * L + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_fin]
    simpa only [B] using hright
  let eA0 : ↑A ≃ Fin (2 * L + 1) := Fintype.equivOfCardEq hAcard
  let eB0 : ↑B ≃ Fin (2 * L + 1) := Fintype.equivOfCardEq hBcard
  let zeroFin : Fin (2 * L + 1) := ⟨0, by omega⟩
  have hsA : s ∈ A := by simp [A, hs]
  have htB : t ∈ B := by simp [B, ht]
  let eA : ↑A ≃ Fin (2 * L + 1) :=
    eA0.trans (Equiv.swap (eA0 ⟨s, hsA⟩) zeroFin)
  let eB : ↑B ≃ Fin (2 * L + 1) :=
    eB0.trans (Equiv.swap (eB0 ⟨t, htB⟩) zeroFin)
  have heAs : eA ⟨s, hsA⟩ = zeroFin := by
    simp [eA]
  have heBt : eB ⟨t, htB⟩ = zeroFin := by
    simp [eB]
  let qNat : V → ℕ := fun v ↦
    if hv0 : p v = 0 then
      let a := eA ⟨v, by simp [A, hv0]⟩
      if a.val ≤ L then a.val else 2 * H - (2 * L + 1) + a.val
    else if hvh : p v = h then
      let b := eB ⟨v, by simp [B, hvh]⟩
      if b.val ≤ L then H + b.val else h + b.val - 1
    else if l v = 0 then
      p v + L
    else
      2 * H - (p v + L)
  have hqLt (v : V) : qNat v < 2 * H := by
    by_cases hv0 : p v = 0
    · simp only [qNat, dif_pos hv0]
      have ha := (eA ⟨v, by simp [A, hv0]⟩).isLt
      split_ifs <;> omega
    · by_cases hvh : p v = h
      · simp only [qNat, dif_neg hv0, dif_pos hvh]
        have hb := (eB ⟨v, by simp [B, hvh]⟩).isLt
        split_ifs <;> omega
      · simp only [qNat, dif_neg hv0, dif_neg hvh]
        have hpv := hp v
        split_ifs <;> omega
  let q : V → Fin (2 * H) := fun v ↦ ⟨qNat v, hqLt v⟩
  have q_s : (q s).val = 0 := by
    change qNat s = 0
    simp only [qNat, dif_pos hs, heAs]
    simp [zeroFin]
  have q_t : (q t).val = H := by
    change qNat t = H
    have ht0 : p t ≠ 0 := by omega
    simp only [qNat, dif_neg ht0, dif_pos ht, heBt]
    simp [zeroFin]
  have q_left (v : V) (hv : p v = 0) :
      (q v).val ≤ L ∨ 2 * H ≤ (q v).val + L := by
    change qNat v ≤ L ∨ 2 * H ≤ qNat v + L
    simp only [qNat, dif_pos hv]
    have ha := (eA ⟨v, by simp [A, hv]⟩).isLt
    split_ifs with hle
    · left
      exact hle
    · right
      omega
  have q_right (v : V) (hv : p v = h) :
      h + L ≤ (q v).val ∧ (q v).val ≤ H + L := by
    change h + L ≤ qNat v ∧ qNat v ≤ H + L
    have hv0 : p v ≠ 0 := by omega
    simp only [qNat, dif_neg hv0, dif_pos hv]
    have hb := (eB ⟨v, by simp [B, hv]⟩).isLt
    split_ifs <;> omega
  have q_interior (v : V) (hv0 : 0 < p v) (hvh : p v < h) :
      (l v = 0 ∧ (q v).val = p v + L) ∨
      (l v = 1 ∧ (q v).val + (p v + L) = 2 * H) := by
    change (l v = 0 ∧ qNat v = p v + L) ∨
      (l v = 1 ∧ qNat v + (p v + L) = 2 * H)
    have hn0 : p v ≠ 0 := by omega
    have hnh : p v ≠ h := by omega
    have hne2 : l v ≠ 2 := by
      intro h2
      rcases hempty v h2 with h0 | hh' <;> omega
    by_cases hl0 : l v = 0
    · left
      refine ⟨hl0, ?_⟩
      simp [qNat, hn0, hnh, hl0]
    · right
      have hl1 : l v = 1 := by
        apply Fin.ext
        have hlt := (l v).isLt
        have h0 : (l v).val ≠ 0 := fun h0 ↦ hl0 (Fin.ext h0)
        have h2 : (l v).val ≠ 2 := fun h2 ↦ hne2 (Fin.ext h2)
        omega
      refine ⟨hl1, ?_⟩
      simp only [qNat, dif_neg hn0, dif_neg hnh, if_neg hl0]
      omega
  have q_injective : Function.Injective q := by
    intro u v huv
    have hval : qNat u = qNat v := congrArg Fin.val huv
    by_cases hu0 : p u = 0
    · by_cases hv0 : p v = 0
      · simp only [qNat, dif_pos hu0, dif_pos hv0] at hval
        have hau := (eA ⟨u, by simp [A, hu0]⟩).isLt
        have hav := (eA ⟨v, by simp [A, hv0]⟩).isLt
        have he : eA ⟨u, by simp [A, hu0]⟩ = eA ⟨v, by simp [A, hv0]⟩ := by
          apply Fin.ext
          split_ifs at hval <;> omega
        exact congrArg Subtype.val (eA.injective he)
      · have hvpos : 0 < p v := Nat.pos_of_ne_zero hv0
        by_cases hvh : p v = h
        · have hle := q_left u hu0
          have hge := q_right v hvh
          change qNat u ≤ L ∨ 2 * H ≤ qNat u + L at hle
          change h + L ≤ qNat v ∧ qNat v ≤ H + L at hge
          omega
        · have hvlt : p v < h := lt_of_le_of_ne (hp v) hvh
          have hle := q_left u hu0
          have hi := q_interior v hvpos hvlt
          change qNat u ≤ L ∨ 2 * H ≤ qNat u + L at hle
          change (l v = 0 ∧ qNat v = p v + L) ∨
            (l v = 1 ∧ qNat v + (p v + L) = 2 * H) at hi
          omega
    · have hupos : 0 < p u := Nat.pos_of_ne_zero hu0
      by_cases huh : p u = h
      · by_cases hvh : p v = h
        · have hu0' : p u ≠ 0 := by omega
          have hv0' : p v ≠ 0 := by omega
          simp only [qNat, dif_neg hu0', dif_pos huh, dif_neg hv0', dif_pos hvh] at hval
          have hbu := (eB ⟨u, by simp [B, huh]⟩).isLt
          have hbv := (eB ⟨v, by simp [B, hvh]⟩).isLt
          have he : eB ⟨u, by simp [B, huh]⟩ = eB ⟨v, by simp [B, hvh]⟩ := by
            apply Fin.ext
            split_ifs at hval <;> omega
          exact congrArg Subtype.val (eB.injective he)
        · by_cases hv0 : p v = 0
          · have hge := q_right u huh
            have hle := q_left v hv0
            change h + L ≤ qNat u ∧ qNat u ≤ H + L at hge
            change qNat v ≤ L ∨ 2 * H ≤ qNat v + L at hle
            omega
          · have hvpos : 0 < p v := Nat.pos_of_ne_zero hv0
            have hvlt : p v < h := lt_of_le_of_ne (hp v) hvh
            have hge := q_right u huh
            have hi := q_interior v hvpos hvlt
            change h + L ≤ qNat u ∧ qNat u ≤ H + L at hge
            change (l v = 0 ∧ qNat v = p v + L) ∨
              (l v = 1 ∧ qNat v + (p v + L) = 2 * H) at hi
            omega
      · have hult : p u < h := lt_of_le_of_ne (hp u) huh
        by_cases hv0 : p v = 0
        · have hi := q_interior u hupos hult
          have hle := q_left v hv0
          change (l u = 0 ∧ qNat u = p u + L) ∨
            (l u = 1 ∧ qNat u + (p u + L) = 2 * H) at hi
          change qNat v ≤ L ∨ 2 * H ≤ qNat v + L at hle
          omega
        · by_cases hvh : p v = h
          · have hi := q_interior u hupos hult
            have hge := q_right v hvh
            change (l u = 0 ∧ qNat u = p u + L) ∨
              (l u = 1 ∧ qNat u + (p u + L) = 2 * H) at hi
            change h + L ≤ qNat v ∧ qNat v ≤ H + L at hge
            omega
          · have hvpos : 0 < p v := Nat.pos_of_ne_zero hv0
            have hvlt : p v < h := lt_of_le_of_ne (hp v) hvh
            rcases q_interior u hupos hult with ⟨hlu, hqu⟩ | ⟨hlu, hqu⟩ <;>
              rcases q_interior v hvpos hvlt with ⟨hlv, hqv⟩ | ⟨hlv, hqv⟩
            · exact hu u v hupos hult (by rw [hlu, hlv]) (by change qNat u = _ at hqu; change qNat v = _ at hqv; omega)
            · change qNat u = _ at hqu; change qNat v + _ = _ at hqv; omega
            · change qNat u + _ = _ at hqu; change qNat v = _ at hqv; omega
            · exact hu u v hupos hult (by rw [hlu, hlv]) (by change qNat u + _ = _ at hqu; change qNat v + _ = _ at hqv; omega)
  have q_bijective : Function.Bijective q :=
    (Fintype.bijective_iff_injective_and_card q).2
      ⟨q_injective, by rw [hcard, Fintype.card_fin]⟩
  let g : V ≃ Fin (2 * H) := Equiv.ofBijective q q_bijective
  refine ⟨g, q_s, q_t, q_left, q_right, q_interior⟩

#print axioms exists_equiv

end

end RingGap
