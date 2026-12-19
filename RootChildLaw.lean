import RootChoice
import TriangleUniformPorts

/-!
# Child law at a root choice

Each child label keeps the uniform law on pairs.
At law A, the root bits are the same as the base bits.
The separation hypothesis applies only to laws B and C.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

private def moveBit {I : Type} [DecidableEq I] (a b : I)
    (F : (I → Bool) → Bool) (o : I → Bool) (z : I) : Bool :=
  if z = a then F o else if z = b then o a else o z

private theorem moveBit_injective {I : Type} [Fintype I] [DecidableEq I]
    (a b : I) (F : (I → Bool) → Bool)
    (hflip : ∀ o, F (flipAt b o) = !F o) :
    Function.Injective (moveBit a b F) := by
  intro o p hop
  by_contra hne
  have hb : o b ≠ p b := by
    intro heq
    apply hne
    funext z
    by_cases hza : z = a
    · subst z
      by_cases hab : a = b
      · simpa [hab] using heq
      · have hz := congrFun hop b
        simpa [moveBit, hab, Ne.symm hab] using hz
    · by_cases hzb : z = b
      · subst z
        exact heq
      · have hz := congrFun hop z
        simpa [moveBit, hza, hzb] using hz
  have hpflip : p = flipAt b o := by
    funext z
    by_cases hzb : z = b
    · subst z
      rw [flipAt_same]
      cases hob : o b <;> cases hpb : p b <;> simp_all
    · rw [flipAt_ne hzb]
      by_cases hza : z = a
      · subst z
        have hz := congrFun hop b
        by_cases hab : a = b
        · exact False.elim (hzb hab)
        · simpa [moveBit, hab, Ne.symm hab] using hz.symm
      · have hz := congrFun hop z
        simpa [moveBit, hza, hzb] using hz.symm
  have ha := congrFun hop a
  have hFa : F o = F p := by simp [moveBit] at ha ⊢; exact ha
  rw [hpflip, hflip] at hFa
  exact (Bool.not_eq_self (F o)).mp hFa.symm

private noncomputable def moveEquiv {I : Type} [Fintype I] [DecidableEq I]
    (a b : I) (F : (I → Bool) → Bool)
    (hflip : ∀ o, F (flipAt b o) = !F o) : Equiv.Perm (I → Bool) :=
  Equiv.ofBijective (moveBit a b F)
    ⟨moveBit_injective a b F hflip,
      Finite.surjective_of_injective (moveBit_injective a b F hflip)⟩

private theorem shift_flip {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (hD : Matching R D) (hs : s ≠ 0) (hr : r ∉ D) (o : I → Bool) :
    shift R D r s (flipAt (mark R D (r, false)).1 o)
        (mark R D (r, true)).1 =
      !shift R D r s o (mark R D (r, true)).1 := by
  have hf := odd_flip_mark hD o (r, false)
  unfold shift
  simp only [hs, hr, ne_eq, not_false_eq_true, true_and, if_true]
  rw [hf]
  cases (mark R D (r, true)).2 <;>
    cases oddBit R D o (r, false) <;>
      cases decide (s = 2) <;>
        cases decide ((R (R (r, true))).1 ∈ D) <;> rfl

private theorem shift_other {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (o : I → Bool) {z : I} (hz : z ≠ (mark R D (r, true)).1) :
    shift R D r s o z = o z := by
  simp [shift, hz]

private noncomputable def shiftMove {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (hD : Matching R D) (hs : s ≠ 0) (hr : r ∉ D) : Equiv.Perm (I → Bool) :=
  moveEquiv (mark R D (r, true)).1 (mark R D (r, false)).1
    (fun o => shift R D r s o (mark R D (r, true)).1)
    (shift_flip R D r s hD hs hr)

@[simp] private theorem shiftMove_at {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (hD : Matching R D) (hs : s ≠ 0) (hr : r ∉ D) (o : I → Bool) :
    shiftMove R D r s hD hs hr o (mark R D (r, true)).1 =
      shift R D r s o (mark R D (r, true)).1 := by
  simp [shiftMove, moveEquiv, moveBit]

private theorem shiftMove_other {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (hD : Matching R D) (hs : s ≠ 0) (hr : r ∉ D) (o : I → Bool)
    {z : I} (hu : z ≠ (mark R D (r, true)).1)
    (hn : z ≠ (mark R D (r, false)).1) :
    shiftMove R D r s hD hs hr o z = shift R D r s o z := by
  simp [shiftMove, moveEquiv, moveBit, hu, hn, shift_other R D r s o hu]

private noncomputable def markedEquiv {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r i : I) :
    Equiv.Perm (I → Bool) :=
  if mark R D (i, false) = (r, true) ∨ mark R D (i, true) = (r, true)
  then flipAt r else Equiv.refl _

private theorem marked_rootBit {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r i : I) (s : Fin 3)
    (hD : Matching R D) (hs : s ≠ 0) (hr : r ∈ D) (hri : i ≠ r)
    (hdist : i ∉ D →
      (mark R D (i, false)).1 ≠ (mark R D (i, true)).1)
    (o : I → Bool) (b : Bool) :
    oddBit R D (markedEquiv R D r i o) (i, b) =
      rootBit R D r s o (i, b) := by
  have hshift (z : I) : shift R D r s o z = o z := by simp [shift, hr]
  have hshiftFun : shift R D r s o = o := funext hshift
  cases b
  · by_cases hf : mark R D (i, false) = (r, true)
    · rw [rootBit, hshiftFun]
      simp only [hs, hf, ne_eq, not_false_eq_true, true_and, decide_true, Bool.xor_true]
      rw [markedEquiv, if_pos (Or.inl hf)]
      have hflip := odd_flip_mark hD o (i, false)
      rw [hf] at hflip
      exact hflip
    · by_cases ht : mark R D (i, true) = (r, true)
      · have hiD : i ∉ D := by
          intro hiD
          have hfirst := congrArg Prod.fst ht
          simp [mark, hiD] at hfirst
          exact hri hfirst
        have hne : r ≠ (mark R D (i, false)).1 := by
          intro he
          apply hdist hiD
          rw [← he]
          simpa using (congrArg Prod.fst ht).symm
        rw [rootBit, hshiftFun]
        simp only [hs, hf, ne_eq, not_false_eq_true, true_and, decide_false,
          Bool.xor_false]
        rw [markedEquiv, if_pos (Or.inr ht)]
        exact odd_flip_ne o (i, false) hne
      · rw [rootBit, hshiftFun]
        simp only [hs, hf, ne_eq, not_false_eq_true, true_and, decide_false,
          Bool.xor_false]
        simp [markedEquiv, hf, ht]
  · by_cases ht : mark R D (i, true) = (r, true)
    · rw [rootBit, hshiftFun]
      simp only [hs, ht, ne_eq, not_false_eq_true, true_and, decide_true, Bool.xor_true]
      rw [markedEquiv, if_pos (Or.inr ht)]
      have hflip := odd_flip_mark hD o (i, true)
      rw [ht] at hflip
      exact hflip
    · by_cases hf : mark R D (i, false) = (r, true)
      · have hiD : i ∉ D := by
          intro hiD
          have hfirst := congrArg Prod.fst hf
          simp [mark, hiD] at hfirst
          exact hri hfirst
        have hne : r ≠ (mark R D (i, true)).1 := by
          intro he
          apply hdist hiD
          simpa [he] using congrArg Prod.fst hf
        rw [rootBit, hshiftFun]
        simp only [hs, ht, ne_eq, not_false_eq_true, true_and, decide_false,
          Bool.xor_false]
        rw [markedEquiv, if_pos (Or.inl hf)]
        exact odd_flip_ne o (i, true) hne
      · rw [rootBit, hshiftFun]
        simp only [hs, ht, ne_eq, not_false_eq_true, true_and, decide_false,
          Bool.xor_false]
        simp [markedEquiv, hf, ht]

private noncomputable def unmarkedEquiv {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r i : I) (s : Fin 3)
    (hD : Matching R D) (hs : s ≠ 0) (hr : r ∉ D) : Equiv.Perm (I → Bool) :=
  if (mark R D (i, false)).1 = (mark R D (r, true)).1 ∨
      (mark R D (i, true)).1 = (mark R D (r, true)).1
  then shiftMove R D r s hD hs hr else Equiv.refl _

private theorem separated_other {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r i : I)
    (hs : separate R D r i)
    (hsee : (mark R D (i, false)).1 = (mark R D (r, true)).1 ∨
      (mark R D (i, true)).1 = (mark R D (r, true)).1)
    (b : Bool)
    (hb : (mark R D (i, b)).1 ≠ (mark R D (r, true)).1) :
    (mark R D (i, b)).1 ≠ (mark R D (r, false)).1 := by
  rcases hs with ⟨c, hc⟩
  cases b <;> cases c
  · exact hc false
  · exfalso
    exact (hc true) (hsee.resolve_left hb)
  · exfalso
    exact (hc true) (hsee.resolve_right hb)
  · exact hc false

private theorem oddBit_shift_other {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (o : I → Bool) (p : I × Bool)
    (hp : (mark R D p).1 ≠ (mark R D (r, true)).1) :
    oddBit R D (shift R D r s o) p = oddBit R D o p := by
  unfold oddBit active
  rw [shift_other R D r s o hp]

private theorem oddBit_shiftMove_at {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (hD : Matching R D) (hs : s ≠ 0) (hr : r ∉ D) (o : I → Bool)
    (p : I × Bool) (hp : (mark R D p).1 = (mark R D (r, true)).1) :
    oddBit R D (shiftMove R D r s hD hs hr o) p =
      oddBit R D (shift R D r s o) p := by
  unfold oddBit active
  rw [hp, shiftMove_at]

private theorem oddBit_shiftMove_other {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (hD : Matching R D) (hs : s ≠ 0) (hr : r ∉ D) (o : I → Bool)
    (p : I × Bool)
    (hu : (mark R D p).1 ≠ (mark R D (r, true)).1)
    (hn : (mark R D p).1 ≠ (mark R D (r, false)).1) :
    oddBit R D (shiftMove R D r s hD hs hr o) p =
      oddBit R D (shift R D r s o) p := by
  unfold oddBit active
  rw [shiftMove_other R D r s hD hs hr o hu hn]

private theorem unmarked_rootBit {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r i : I) (s : Fin 3)
    (hD : Matching R D) (hs : s ≠ 0) (hr : r ∉ D)
    (hsep : i ∉ D → separate R D r i)
    (o : I → Bool) (b : Bool) :
    oddBit R D (unmarkedEquiv R D r i s hD hs hr o) (i, b) =
      rootBit R D r s o (i, b) := by
  have hroot : mark R D (i, b) ≠ (r, true) := by
    intro heq
    exact hr (by simpa [heq] using mark_mem hD (i, b))
  rw [rootBit]
  simp only [hs, hroot, ne_eq, not_false_eq_true, true_and, decide_false,
    Bool.xor_false]
  by_cases hsee : (mark R D (i, false)).1 = (mark R D (r, true)).1 ∨
      (mark R D (i, true)).1 = (mark R D (r, true)).1
  · rw [unmarkedEquiv, if_pos hsee]
    by_cases hb : (mark R D (i, b)).1 = (mark R D (r, true)).1
    · exact oddBit_shiftMove_at R D r s hD hs hr o (i, b) hb
    · by_cases hiD : i ∈ D
      · have hmark (c : Bool) : mark R D (i, c) = (i, c) := by simp [mark, hiD]
        have hiu : i = (mark R D (r, true)).1 := by
          rcases hsee with hf | ht
          · simpa [hmark] using hf
          · simpa [hmark] using ht
        exfalso
        apply hb
        exact (congrArg Prod.fst (hmark b)).trans hiu
      · exact oddBit_shiftMove_other R D r s hD hs hr o (i, b) hb
          (separated_other R D r i (hsep hiD) hsee b hb)
  · rw [unmarkedEquiv, if_neg hsee]
    have hb : (mark R D (i, b)).1 ≠ (mark R D (r, true)).1 := by
      intro heq
      apply hsee
      cases b
      · exact Or.inl heq
      · exact Or.inr heq
    exact (oddBit_shift_other R D r s o (i, b) hb).symm

private theorem rootBit_of_mark_eq {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (E : Equiv.Perm (I → Bool)) (o : I → Bool) (p q : I × Bool)
    (hm : mark R D p = mark R D q)
    (hq : oddBit R D (E o) q = rootBit R D r s o q) :
    oddBit R D (E o) p = rootBit R D r s o p := by
  unfold rootBit at hq ⊢
  unfold oddBit active at hq ⊢
  rw [hm]
  generalize (E o (mark R D q).1 == (mark R D q).2) = A at hq ⊢
  generalize (shift R D r s o (mark R D q).1 == (mark R D q).2) = B at hq ⊢
  generalize decide ((R (R q)).1 ∈ D) = C at hq
  generalize decide ((R (R p)).1 ∈ D) = C' at ⊢
  generalize decide (s ≠ 0 ∧ mark R D q = (r, true)) = K at hq ⊢
  cases A <;> cases B <;> cases C <;> cases C' <;> cases K <;> simp_all

private noncomputable def rootEquiv {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3) (i : I)
    (hD : Matching R D) : Equiv.Perm (I → Bool) :=
  if hs : s = 0 then Equiv.refl _
  else if hr : r ∈ D then markedEquiv R D r i
  else unmarkedEquiv R D r i s hD hs hr

private theorem rootPorts_eq_ports {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3) (i : I)
    (htri : ∀ p, R (R (R p)) = p) (hD : Matching R D) (hri : i ≠ r)
    (hdist : i ∉ D →
      (mark R D (i, false)).1 ≠ (mark R D (i, true)).1)
    (hsep : s ≠ 0 → r ∉ D → i ∉ D → separate R D r i)
    (o : I → Bool) :
    rootPorts R D r s o i = ports R D (rootEquiv R D r s i hD o) i := by
  funext q
  by_cases hs : s = 0
  · subst s
    have hshift : shift R D r 0 o = o := by
      funext z
      simp [shift]
    fin_cases q <;> simp [rootPorts, ports, rootEquiv, rootBit, hshift]
  · by_cases hr : r ∈ D
    · have hfalse := marked_rootBit R D r i s hD hs hr hri hdist o false
      have htrue := marked_rootBit R D r i s hD hs hr hri hdist o true
      fin_cases q
      · simpa [rootPorts, ports, rootEquiv, hs, hr] using hfalse.symm
      · simp only [rootPorts, ports]
        rw [rootEquiv, dif_neg hs, dif_pos hr]
        exact (rootBit_of_mark_eq R D r s (markedEquiv R D r i) o
          (R (R (i, false))) (i, false) (mark_rotate_two htri hD (i, false))
          hfalse).symm
      · simpa [rootPorts, ports, rootEquiv, hs, hr] using htrue.symm
      · simp only [rootPorts, ports]
        rw [rootEquiv, dif_neg hs, dif_pos hr]
        exact (rootBit_of_mark_eq R D r s (markedEquiv R D r i) o
          (R (R (i, true))) (i, true) (mark_rotate_two htri hD (i, true))
          htrue).symm
    · have hfalse := unmarked_rootBit R D r i s hD hs hr (hsep hs hr) o false
      have htrue := unmarked_rootBit R D r i s hD hs hr (hsep hs hr) o true
      fin_cases q
      · simpa [rootPorts, ports, rootEquiv, hs, hr] using hfalse.symm
      · simp only [rootPorts, ports]
        rw [rootEquiv, dif_neg hs, dif_neg hr]
        exact (rootBit_of_mark_eq R D r s (unmarkedEquiv R D r i s hD hs hr) o
          (R (R (i, false))) (i, false) (mark_rotate_two htri hD (i, false))
          hfalse).symm
      · simpa [rootPorts, ports, rootEquiv, hs, hr] using htrue.symm
      · simp only [rootPorts, ports]
        rw [rootEquiv, dif_neg hs, dif_neg hr]
        exact (rootBit_of_mark_eq R D r s (unmarkedEquiv R D r i s hD hs hr) o
          (R (R (i, true))) (i, true) (mark_rotate_two htri hD (i, true))
          htrue).symm

/-- Each child label keeps the uniform law on pairs for a root choice.
The separation hypothesis applies only when `s ≠ 0`. -/
theorem root_child_law {I : Type} [Fintype I] [DecidableEq I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3 * k) → Finset I}
    (hk : 0 < k) (htri : ∀ p, R (R (R p)) = p)
    (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hdist : ∀ j i, i ∉ D j →
      (mark R (D j) (i, false)).1 ≠ (mark R (D j) (i, true)).1)
    (r : I) (s : Fin 3) (i : I) (hi : i ≠ r)
    (hsep : s ≠ 0 → ∀ j, r ∉ D j → i ∉ D j → separate R (D j) r i) :
    ∃ t : Fin (3 * k) × (I → Bool) → Pattern,
      Projects law t (corner 0) ∧
        ∀ x q, parity (t x) q = rootPorts R (D x.1) r s x.2 i q := by
  classical
  rcases uniform_ports hk htri hd hfreq hdist i with ⟨t₀, hp₀, ht₀⟩
  let E : Fin (3 * k) → Equiv.Perm (I → Bool) := fun j =>
    rootEquiv R (D j) r s i (hd j)
  let Φ : Equiv.Perm (Fin (3 * k) × (I → Bool)) :=
    { toFun := fun x => (x.1, E x.1 x.2)
      invFun := fun x => (x.1, (E x.1).symm x.2)
      left_inv := by
        intro x
        exact Prod.ext rfl ((E x.1).left_inv x.2)
      right_inv := by
        intro x
        exact Prod.ext rfl ((E x.1).right_inv x.2) }
  let t : Fin (3 * k) × (I → Bool) → Pattern := fun x => t₀ (Φ x)
  have hp : Projects law t (corner 0) := by
    intro z b
    have he := Equiv.sum_comp Φ
      (fun x => if t₀ x = (z, b) then law x else 0)
    change (∑ x, if t₀ (Φ x) = (z, b) then law x else 0) = corner 0 z b
    have hlaw (x : Fin (3 * k) × (I → Bool)) : law (Φ x) = law x := rfl
    simp_rw [hlaw] at he
    rw [he]
    exact hp₀ z b
  refine ⟨t, hp, ?_⟩
  rintro ⟨j, o⟩ q
  change parity (t₀ (j, E j o)) q = rootPorts R (D j) r s o i q
  rw [ht₀]
  change ports R (D j) (E j o) i q = rootPorts R (D j) r s o i q
  simpa [E] using congrFun
    (rootPorts_eq_ports R (D j) r s i htri (hd j) hi (hdist j i)
      (fun hs => hsep hs j) o).symm q

#print axioms root_child_law

end
end CutParityLaw.Triangles
