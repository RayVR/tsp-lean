import TriangleMean

/-!
# A uniform pair of odd ports at each label

One change of a binary choice interchanges the two types of opposite pairs.
A change of all choices interchanges each pair with its complement.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [DecidableEq I]
variable {R : Equiv.Perm (I × Bool)} {D : Finset I}

theorem matching_cases (hD : Matching R D) (p : I × Bool) :
    (p.1 ∈ D ∧ (R p).1 ∉ D ∧ (R (R p)).1 ∉ D) ∨
    (p.1 ∉ D ∧ (R p).1 ∈ D ∧ (R (R p)).1 ∉ D) ∨
    (p.1 ∉ D ∧ (R p).1 ∉ D ∧ (R (R p)).1 ∈ D) := by
  have h := hD p
  unfold Hits at h
  by_cases h0 : p.1 ∈ D <;>
    by_cases h1 : (R p).1 ∈ D <;>
      by_cases h2 : (R (R p)).1 ∈ D <;> simp_all

theorem mark_mem (hD : Matching R D) (p : I × Bool) :
    (mark R D p).1 ∈ D := by
  rcases matching_cases hD p with h | h | h
  · simp [mark, h.1]
  · simp [mark, h.1, h.2.1]
  · simp [mark, h.1, h.2.1, h.2.2]

theorem mark_rotate (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (p : I × Bool) :
    mark R D (R p) = mark R D p := by
  rcases matching_cases hD p with h | h | h
  · simp [mark, h.1, h.2.1, h.2.2, htri]
  · simp [mark, h.1, h.2.1, h.2.2, htri]
  · simp [mark, h.1, h.2.1, h.2.2, htri]

theorem mark_rotate_two (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (p : I × Bool) :
    mark R D (R (R p)) = mark R D p := by
  rw [mark_rotate htri hD, mark_rotate htri hD]

private theorem active_rotate (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (o : I → Bool) (p : I × Bool) :
    active R D o (R p) = active R D o p := by
  simp [active, mark_rotate htri hD]

private theorem active_rotate_two (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (o : I → Bool) (p : I × Bool) :
    active R D o (R (R p)) = active R D o p := by
  simp [active, mark_rotate_two htri hD]

theorem odd_pair (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (o : I → Bool) (p : I × Bool) :
    (oddBit R D o p ≠ oddBit R D o (R (R p))) ↔ p.1 ∉ D := by
  rcases matching_cases hD p with h | h | h
  all_goals
    simp [oddBit, active_rotate_two htri hD, h.1, h.2.1, h.2.2, htri]

theorem odd_marked
    (hD : Matching R D) (o : I → Bool) {i : I} (hi : i ∈ D) (b : Bool) :
    oddBit R D o (i, b) = (o i == b) := by
  have h := matching_cases hD (i, b)
  rcases h with h | h | h
  · simp [oddBit, active, mark, hi, h.2.2]
  · exact False.elim (h.1 hi)
  · exact False.elim (h.1 hi)

private def encode (z : Fin 4 → Bool) : Pattern :=
  (if z 0 = z 1 then 2 else if z 0 = z 2 then 1 else 0, !z 0)

private theorem encode_parity (z : Fin 4 → Bool)
    (h01 : (z 0 ≠ z 1) = (z 2 ≠ z 3))
    (hne : ∃ q, z 0 ≠ z q) :
    ∀ q, parity (encode z) q = z q := by
  intro q
  fin_cases q <;>
    cases h0 : z 0 <;> cases h1 : z 1 <;> cases h2 : z 2 <;> cases h3 : z 3 <;>
      simp_all [encode, parity, stateBit, baseBit] <;>
        rcases hne with ⟨q, hq⟩ <;> fin_cases q <;> simp_all

def incidence (R : Equiv.Perm (I × Bool)) (i : I) : Fin 4 → I × Bool :=
  ![(i, false), R (R (i, false)), (i, true), R (R (i, true))]

theorem ports_eq_incidence (o : I → Bool) (i : I) (q : Fin 4) :
    ports R D o i q = oddBit R D o (incidence R i q) := by
  fin_cases q <;> rfl

private theorem ports_pair (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (o : I → Bool) (i : I) :
    (ports R D o i 0 ≠ ports R D o i 1) =
      (ports R D o i 2 ≠ ports R D o i 3) := by
  change (oddBit R D o (i, false) ≠ oddBit R D o (R (R (i, false)))) =
    (oddBit R D o (i, true) ≠ oddBit R D o (R (R (i, true))))
  rw [odd_pair htri hD, odd_pair htri hD]

private theorem ports_nonconstant (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D) (o : I → Bool) (i : I) :
    ∃ q, ports R D o i 0 ≠ ports R D o i q := by
  by_cases hi : i ∈ D
  · refine ⟨2, ?_⟩
    change oddBit R D o (i, false) ≠ oddBit R D o (i, true)
    rw [odd_marked hD o hi false, odd_marked hD o hi true]
    cases o i <;> simp
  · refine ⟨1, ?_⟩
    simpa [ports_eq_incidence, incidence] using (odd_pair htri hD o (i, false)).2 hi

def flipAt (a : I) : Equiv.Perm (I → Bool) where
  toFun o z := if z = a then !o z else o z
  invFun o z := if z = a then !o z else o z
  left_inv o := by
    funext z
    by_cases h : z = a <;> simp [h]
  right_inv o := by
    funext z
    by_cases h : z = a <;> simp [h]

@[simp] theorem flipAt_same (a : I) (o : I → Bool) :
    flipAt a o a = !o a := by
  simp [flipAt]

theorem flipAt_ne {a b : I} (h : b ≠ a) (o : I → Bool) :
    flipAt a o b = o b := by
  simp [flipAt, h]

theorem odd_flip_mark (hD : Matching R D) (o : I → Bool) (p : I × Bool) :
    oddBit R D (flipAt (mark R D p).1 o) p = !oddBit R D o p := by
  have hm := mark_mem hD p
  unfold oddBit active
  rw [flipAt_same]
  cases o (mark R D p).1 <;> cases (mark R D p).2 <;>
    cases decide ((R (R p)).1 ∈ D) <;> simp

theorem odd_flip_ne (o : I → Bool) (p : I × Bool) {a : I}
    (ha : a ≠ (mark R D p).1) :
    oddBit R D (flipAt a o) p = oddBit R D o p := by
  unfold oddBit active
  rw [flipAt_ne ha.symm]

theorem pattern_law [Fintype I] {k : ℕ}
    {t : Fin (3*k) × (I → Bool) → Pattern} {w : Fin 4 → Bool → ℝ}
    (hc : ∀ j o, t (j,fun i => !o i) = ((t (j,o)).1,!(t (j,o)).2))
    (hm : ∀ s b, (∑ x, law x * (if (t x).1 = s then (1 : ℝ) else 0)) = 2 * w s b) :
    Projects law t w := by
  intro s b
  let f (x) : ℝ := if t x = (s,b) then 1 else 0
  have hd (x) : f x + f (x.1,fun i => !x.2 i) =
      if (t x).1 = s then 1 else 0 := by
    rcases x with ⟨j,o⟩
    dsimp only [f]
    rw [hc]
    rcases t (j,o) with ⟨a,c⟩
    by_cases ha : a = s <;> cases b <;> cases c <;> simp [ha]
  have h := paired_mean f
  simp_rw [hd,hm s b] at h
  simpa [f,mul_ite] using (mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num) h).symm

/-- A matched label gives zero. A cross division gives one of two opposite signs. -/
def crossSign (D : Finset I) (i : I) (a b : Bool) : ℝ :=
  if i ∈ D then 0 else if a = b then 1 else -1

/-- Opposite signs cancel, even when they come from different matchings. -/
theorem balanced_ports [Fintype I] {k : ℕ} {D : Fin (3*k) → Finset I}
    (hk : 0 < k) (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k) (i : I)
    (z : Fin (3*k) × (I → Bool) → Fin 4 → Bool)
    (hp : ∀ x, (z x 0 ≠ z x 1) = (z x 2 ≠ z x 3))
    (hne : ∀ x, ∃ q, z x 0 ≠ z x q)
    (he : ∀ x, z x 0 = z x 1 ↔ i ∈ D x.1)
    (hc : ∀ j o q, z (j, fun a => !o a) q = !z (j,o) q)
    (hsign : ∑ x, crossSign (D x.1) i (z x 0) (z x 2) = 0) :
    ∃ t : Fin (3*k) × (I → Bool) → Pattern,
      Projects law t (corner 0) ∧ ∀ x q, parity (t x) q = z x q := by
  let t := fun x => encode (z x)
  let d (s : Fin 4) (x : Fin (3*k) × (I → Bool)) : ℝ :=
    if (t x).1 = s then 1 else 0
  have h₂ : ∑ x, law x * d 2 x = 1/3 := by
    refine Eq.trans ?_ (mark_mass hk hfreq i)
    refine sum_congr rfl fun x _ => ?_
    by_cases hi : i ∈ D x.1 <;> simp [d,t,encode,he,hi]
    split <;> simp +decide
  have h₀₁ : ∑ x, law x * d 1 x = ∑ x, law x * d 0 x := by
    have h x : d 1 x - d 0 x = crossSign (D x.1) i (z x 0) (z x 2) := by
      by_cases hi : i ∈ D x.1 <;> simp [d,t,encode,he,hi,crossSign]
      split <;> simp +decide
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp only [← mul_sub, h, law, ← mul_sum, hsign, mul_zero]
  have hs (x) : d 0 x + d 1 x + d 2 x = 1 ∧ d 3 x = 0 := by
    simp only [d,t,encode]
    split <;> first | simp +decide; done | split <;> simp +decide
  have hsum : ∑ x, law x * d 0 x + ∑ x, law x * d 1 x + ∑ x, law x * d 2 x = 1 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    simp only [← mul_add,(fun x => (hs x).1),mul_one,total_law hk]
  refine ⟨t,pattern_law ?_ ?_,fun x => encode_parity (z x) (hp x) (hne x)⟩
  · intro j o
    simp only [t,encode,hc,
      show ∀ a b : Bool, ((!a) = (!b)) = (a = b) from by decide]
  intro s b
  change (∑ x, law x * d s x) = _
  fin_cases s <;> simp +decide [corner,show ∀ x, d 3 x = 0 from fun x => (hs x).2] <;>
    linarith

theorem flip_zero [Fintype I] (a : I) (f : (I → Bool) → ℝ)
    (h : ∀ o, f (flipAt a o) = - f o) : ∑ o, f o = 0 := by
  have he := Equiv.sum_comp (flipAt a) f
  simp_rw [h, sum_neg_distrib] at he
  linarith

theorem uniform_ports {I : Type} [Fintype I] [DecidableEq I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3 * k) → Finset I}
    (hk : 0 < k) (htri : ∀ p, R (R (R p)) = p)
    (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hdist : ∀ j i, i ∉ D j →
      (mark R (D j) (i, false)).1 ≠ (mark R (D j) (i, true)).1)
    (i : I) :
    ∃ t : Fin (3 * k) × (I → Bool) → Pattern,
      Projects law t (corner 0) ∧
        ∀ x q, parity (t x) q = ports R (D x.1) x.2 i q := by
  apply balanced_ports hk hfreq i (fun x => ports R (D x.1) x.2 i)
    (fun x => ports_pair htri (hd x.1) x.2 i)
    (fun x => ports_nonconstant htri (hd x.1) x.2 i)
    (fun x => not_iff_not.mp (odd_pair htri (hd x.1) x.2 (i,false)))
    (fun j o q => by simp only [ports_eq_incidence,odd_compl])
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ => ?_
  let a := (mark R (D j) (i,false)).1
  refine flip_zero a _ fun o => ?_
  by_cases hi : i ∈ D j
  · simp [crossSign,hi]
  have h₀ : ports R (D j) (flipAt a o) i 0 = !ports R (D j) o i 0 :=
    odd_flip_mark (hd j) o (i,false)
  have h₁ : ports R (D j) (flipAt a o) i 2 = ports R (D j) o i 2 :=
    odd_flip_ne o (i,true) (hdist j i hi)
  simp only [crossSign,hi,↓reduceIte,h₀,h₁]
  cases ports R (D j) o i 0 <;> cases ports R (D j) o i 2 <;> simp

#print axioms balanced_ports
#print axioms uniform_ports

end
end CutParityLaw.Triangles
