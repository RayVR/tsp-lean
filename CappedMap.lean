import StretchRails

/-!
Boundary multiplicities give a rectangular coordinate system for capped rails.
-/

namespace CappedRails

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The coordinate map puts each boundary in its cap. -/
theorem exists_equiv (h L : ℕ) (hh : 3 ≤ h)
    (l : V → Fin 3) (p : V → ℕ)
    (hpos : ∀ v, p v ≤ h)
    (hcover : ∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, l v = i ∧ p v = j)
    (hu : StretchRails.InteriorUnique h l p)
    (hleft : (univ.filter fun v ↦ p v = 0).card = 3 * (L + 1))
    (hright : (univ.filter fun v ↦ p v = h).card = 3 * (L + 1)) :
    ∃ g : V ≃ (Fin 3 × Fin (h + 2 * L + 1)),
      (∀ v, p v = 0 → (g v).2.val ≤ L) ∧
      (∀ v, p v = h → h + L ≤ (g v).2.val) ∧
      (∀ v, 0 < p v → p v < h →
        (g v).1 = l v ∧ (g v).2.val = p v + L) := by
  classical
  let A : Finset V := univ.filter fun v ↦ p v = 0
  let B : Finset V := univ.filter fun v ↦ p v = h
  have hAcard : Fintype.card ↑A = Fintype.card (Fin 3 × Fin (L + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
    simpa only [A] using hleft
  have hBcard : Fintype.card ↑B = Fintype.card (Fin 3 × Fin (L + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
    simpa only [B] using hright
  let eA : ↑A ≃ (Fin 3 × Fin (L + 1)) := Fintype.equivOfCardEq hAcard
  let eB : ↑B ≃ (Fin 3 × Fin (L + 1)) := Fintype.equivOfCardEq hBcard
  let q : V → Fin 3 × Fin (h + 2 * L + 1) := fun v ↦
    if hv0 : p v = 0 then
      let a := eA ⟨v, by simp [A, hv0]⟩
      (a.1, ⟨a.2.val, by omega⟩)
    else if hvh : p v = h then
      let b := eB ⟨v, by simp [B, hvh]⟩
      (b.1, ⟨h + L + b.2.val, by omega⟩)
    else
      (l v, ⟨p v + L, by have := hpos v; omega⟩)
  have q_left (v : V) (hv : p v = 0) :
      (q v).2.val ≤ L := by
    simp only [q, dif_pos hv]
    exact Nat.le_of_lt_succ (eA ⟨v, by simp [A, hv]⟩).2.isLt
  have q_right (v : V) (hv : p v = h) :
      h + L ≤ (q v).2.val := by
    have hv0 : p v ≠ 0 := by omega
    simp only [q, dif_neg hv0, dif_pos hv]
    omega
  have q_interior (v : V) (hv0 : 0 < p v) (hvh : p v < h) :
      (q v).1 = l v ∧ (q v).2.val = p v + L := by
    have hn0 : p v ≠ 0 := by omega
    have hnh : p v ≠ h := by omega
    simp [q, hn0, hnh]
  have q_injective : Function.Injective q := by
    intro u v huv
    by_cases hu0 : p u = 0
    · by_cases hv0 : p v = 0
      · have huv' := huv
        simp only [q, dif_pos hu0, dif_pos hv0] at huv'
        have he : eA ⟨u, by simp [A, hu0]⟩ = eA ⟨v, by simp [A, hv0]⟩ := by
          apply Prod.ext
          · exact congrArg (fun x ↦ x.1) huv'
          · apply Fin.ext
            exact congrArg (fun x ↦ x.2.val) huv'
        exact congrArg Subtype.val (eA.injective he)
      · have hvpos : 0 < p v := Nat.pos_of_ne_zero hv0
        by_cases hvh : p v = h
        · have hle := q_left u hu0
          have hge := q_right v hvh
          rw [huv] at hle
          omega
        · have hvlt : p v < h := lt_of_le_of_ne (hpos v) hvh
          have hle := q_left u hu0
          have hi := (q_interior v hvpos hvlt).2
          rw [huv] at hle
          omega
    · have hupos : 0 < p u := Nat.pos_of_ne_zero hu0
      by_cases huh : p u = h
      · by_cases hvh : p v = h
        · have hu0' : p u ≠ 0 := by omega
          have hv0' : p v ≠ 0 := by omega
          have huv' := huv
          simp only [q, dif_neg hu0', dif_pos huh, dif_neg hv0', dif_pos hvh] at huv'
          have he : eB ⟨u, by simp [B, huh]⟩ = eB ⟨v, by simp [B, hvh]⟩ := by
            apply Prod.ext
            · exact congrArg (fun x ↦ x.1) huv'
            · apply Fin.ext
              have heq := congrArg (fun x ↦ x.2.val) huv'
              exact Nat.add_left_cancel heq
          exact congrArg Subtype.val (eB.injective he)
        · by_cases hv0 : p v = 0
          · have hge := q_right u huh
            have hle := q_left v hv0
            rw [huv] at hge
            omega
          · have hvpos : 0 < p v := Nat.pos_of_ne_zero hv0
            have hvlt : p v < h := lt_of_le_of_ne (hpos v) hvh
            have hge := q_right u huh
            have hi := (q_interior v hvpos hvlt).2
            rw [huv] at hge
            omega
      · have hult : p u < h := lt_of_le_of_ne (hpos u) huh
        by_cases hv0 : p v = 0
        · have hi := (q_interior u hupos hult).2
          have hle := q_left v hv0
          rw [huv] at hi
          omega
        · by_cases hvh : p v = h
          · have hi := (q_interior u hupos hult).2
            have hge := q_right v hvh
            rw [huv] at hi
            omega
          · have hvpos : 0 < p v := Nat.pos_of_ne_zero hv0
            have hvlt : p v < h := lt_of_le_of_ne (hpos v) hvh
            have hlane : l u = l v := by
              rw [← (q_interior u hupos hult).1, ← (q_interior v hvpos hvlt).1]
              exact congrArg (fun x ↦ x.1) huv
            have hposition : p u = p v := by
              have huq := (q_interior u hupos hult).2
              have hvq := (q_interior v hvpos hvlt).2
              rw [huv] at huq
              omega
            exact hu u v hupos hult hlane hposition
  have q_surjective : Function.Surjective q := by
    intro x
    by_cases hxL : x.2.val ≤ L
    · let a : Fin 3 × Fin (L + 1) := (x.1, ⟨x.2.val, by omega⟩)
      let v : ↑A := eA.symm a
      refine ⟨v, ?_⟩
      have hv0 : p v = 0 := by
        simpa only [A, mem_filter, mem_univ, true_and] using v.property
      have hea : eA v = a := eA.apply_symm_apply a
      change q v = x
      simp only [q, dif_pos hv0]
      refine Prod.ext ?_ ?_
      · change (eA v).1 = x.1
        simpa only [a] using congrArg Prod.fst hea
      · apply Fin.ext
        change (eA v).2.val = x.2.val
        simpa only [a] using congrArg (fun y ↦ y.2.val) hea
    · by_cases hxR : h + L ≤ x.2.val
      · have hidx : x.2.val - (h + L) < L + 1 := by
          have hx := x.2.isLt
          omega
        let b : Fin 3 × Fin (L + 1) :=
          (x.1, ⟨x.2.val - (h + L), hidx⟩)
        let v : ↑B := eB.symm b
        refine ⟨v, ?_⟩
        have hvh : p v = h := by
          simpa only [B, mem_filter, mem_univ, true_and] using v.property
        have hv0 : p v ≠ 0 := by omega
        have heb : eB v = b := eB.apply_symm_apply b
        change q v = x
        simp only [q, dif_neg hv0, dif_pos hvh]
        refine Prod.ext ?_ ?_
        · change (eB v).1 = x.1
          simpa only [b] using congrArg Prod.fst heb
        · apply Fin.ext
          change h + L + (eB v).2.val = x.2.val
          have hval := congrArg (fun y ↦ y.2.val) heb
          simp only [b] at hval
          omega
      · let j := x.2.val - L
        have hjpos : 0 < j := by dsimp only [j]; omega
        have hjlt : j < h := by dsimp only [j]; omega
        obtain ⟨v, hl, hp⟩ := hcover x.1 j (by omega)
        refine ⟨v, ?_⟩
        have hvpos : 0 < p v := by omega
        have hvlt : p v < h := by omega
        have hqi := q_interior v hvpos hvlt
        refine Prod.ext ?_ ?_
        · rw [hqi.1, hl]
        · apply Fin.ext
          rw [hqi.2, hp]
          dsimp only [j]
          omega
  let g : V ≃ (Fin 3 × Fin (h + 2 * L + 1)) := Equiv.ofBijective q ⟨q_injective, q_surjective⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro v hv
    exact q_left v hv
  · intro v hv
    exact q_right v hv
  · intro v hv0 hvh
    exact q_interior v hv0 hvh

#print axioms exists_equiv

end

end CappedRails
