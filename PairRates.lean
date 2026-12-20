import PairFold

/-!
# Rate extension with one Boolean value

This module extends a distribution on `Ω` to `Ω × Bool`.
The new Boolean value is different from `a` and from `c` with rate `2 / 3`.
Its rate with `b` and with `d` is equal to or less than `2 / 3`.
-/

namespace RailBridge.Paired
open Finset
variable {Ω : Type} [Fintype Ω]

private lemma diff_eq_of_xor {x y u v : Bool} (h : (x ^^ y) = (u ^^ v)) :
    diff x y = diff u v := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all [diff]

private lemma rate_snd (q : Ω × Bool → ℝ) (x : Ω → Bool) :
    rate q (fun i => x i.1) Prod.snd = ∑ i, q (i, !(x i)) := by
  simp only [rate, Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp [diff]

private lemma rate_snd_le_of_pair {p : Ω → ℝ} {q : Ω × Bool → ℝ}
    (hp1 : ∑ i, p i = 1) (hq0 : ∀ i, 0 ≤ q i)
    (hqm : ∀ i, q (i, false) + q (i, true) = p i)
    {x y : Ω → Bool} (hxy : rate p x y = 2 / 3)
    (hx : rate q (fun i => x i.1) Prod.snd = 2 / 3) :
    rate q (fun i => y i.1) Prod.snd ≤ 2 / 3 := by
  have hsum : rate q (fun i => y i.1) Prod.snd + rate q (fun i => x i.1) Prod.snd ≤
      2 * (∑ i, p i) - rate p x y := by
    rw [rate_snd, rate_snd, ← sum_add_distrib, mul_sum, rate, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have h0 := hq0 (i, false)
    have h1 := hq0 (i, true)
    have hm := hqm i
    cases x i <;> cases y i <;> simp [diff] <;> linarith
  linarith

theorem rate_extension (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (a b c d : Ω → Bool) (hab : rate p a b = 2/3) (hac : rate p a c ≤ 2/3)
    (he : ∀ i, (a i ^^ b i) = (c i ^^ d i)) :
    ∃ q : Ω × Bool → ℝ, (∀ i, 0 ≤ q i) ∧ (∀ i, q (i,false) + q (i,true) = p i) ∧
      rate q (fun i => a i.1) Prod.snd = 2/3 ∧
      rate q (fun i => c i.1) Prod.snd = 2/3 ∧
      rate q (fun i => b i.1) Prod.snd ≤ 2/3 ∧
      rate q (fun i => d i.1) Prod.snd ≤ 2/3 := by
  let r : ℝ := rate p a c
  let z : ℝ := (2 / 3 - r / 2) / (1 - r)
  have hr : 0 < 1 - r := by linarith
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hr.le
  have hz1 : z ≤ 1 := (div_le_one hr).2 (by linarith)
  let q : Ω × Bool → ℝ := fun x =>
    p x.1 * if a x.1 = c x.1 then (if x.2 = a x.1 then 1 - z else z) else 1 / 2
  have hq0 : ∀ x, 0 ≤ q x := fun x => by
    dsimp only [q]
    refine mul_nonneg (hp x.1) ?_
    split_ifs <;> linarith
  have hqm : ∀ i, q (i, false) + q (i, true) = p i := fun i => by
    dsimp only [q]
    cases a i <;> cases c i <;> simp <;> ring
  have hqa : rate q (fun i => a i.1) Prod.snd = 2 / 3 := by
    rw [rate_snd]
    have hpt : ∀ i, q (i, !(a i)) = z * p i + (1 / 2 - z) * (p i * diff (a i) (c i)) := fun i => by
      dsimp only [q]
      cases a i <;> cases c i <;> simp [diff] <;> ring
    have hzr : z * (1 - r) = 2 / 3 - r / 2 := div_mul_cancel₀ _ hr.ne'
    calc
      ∑ i, q (i, !(a i))
        = ∑ i, (z * p i + (1 / 2 - z) * (p i * diff (a i) (c i))) :=
          Finset.sum_congr rfl fun i _ => hpt i
      _ = z * (∑ i, p i) + (1 / 2 - z) * r := by
          simp only [sum_add_distrib, ← mul_sum, r, rate]
      _ = z * (1 - r) + r / 2 := by rw [hp1]; ring
      _ = 2 / 3 := by linarith
  have hqc : rate q (fun i => c i.1) Prod.snd = 2 / 3 := by
    rw [← hqa, rate_snd, rate_snd]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [q]
    cases a i <;> cases c i <;> simp
  have hqb : rate q (fun i => b i.1) Prod.snd ≤ 2 / 3 :=
    rate_snd_le_of_pair hp1 hq0 hqm hab hqa
  have hcd : rate p c d = 2 / 3 := by
    rw [← hab]
    exact Finset.sum_congr rfl fun i _ => by rw [diff_eq_of_xor (he i).symm]
  have hqd : rate q (fun i => d i.1) Prod.snd ≤ 2 / 3 :=
    rate_snd_le_of_pair hp1 hq0 hqm hcd hqc
  exact ⟨q, hq0, hqm, hqa, hqc, hqb, hqd⟩

#print axioms rate_extension

end RailBridge.Paired

/-!
# Distribution for a pair of parallel edges

The other four edges have colors `a,b` at one end and `c,d` at the other end.
The two pairs have the same parity.
The two new edges have this parity. All other edges keep their joint distribution.
-/

namespace RailBridge.Paired
open Finset

variable {E Ω : Type} [Fintype Ω] {r s a b c d : E}

theorem even_bits (x y z w : Bool) :
    Even (x.toNat + (y.toNat + (z.toNat + w.toNat))) ↔ (x ^^ y) = (z ^^ w) := by
  rw [Nat.even_iff]
  revert x y z w
  decide

theorem sep_xor {p : Ω → ℝ} {x : Ω → E → Bool}
    (h : ∀ i, (x i a ^^ x i b) = (x i c ^^ x i d)) :
    sep p x a b = sep p x c d := by
  apply sum_congr rfl
  intro i _
  have hh : ∀ t u v w, (t ^^ u) = (v ^^ w) → diff t u = diff v w := by
    intro t u v w
    cases t <;> cases u <;> cases v <;> cases w <;> simp [diff]
  exact congrArg (fun z => p i * z) (hh _ _ _ _ (h i))

theorem sep_relay {p : Ω → ℝ} {x : Ω → E → Bool}
    {q : Ω × Bool → ℝ} {y : Ω × Bool → E → Bool}
    (hm : ∀ i, q (i,false) + q (i,true) = p i)
    (ha : ∀ i, y i a = x i.1 a) (hb : ∀ i, y i b = x i.1 b) :
    sep q y a b = sep p x a b := by
  rw [sep, rate, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [ha, hb, Fintype.sum_bool]
  rw [add_comm, ← add_mul, hm]

/-- Only the parallel pair can change colors. -/
theorem relay [DecidableEq E] (hrs : r ≠ s)
    (har : a ≠ r) (has : a ≠ s) (hbr : b ≠ r) (hbs : b ≠ s)
    (hcr : c ≠ r) (hcs : c ≠ s) (hdr : d ≠ r) (hds : d ≠ s)
    (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (x : Ω → E → Bool) (hab : sep p x a b = 2/3) (hac : sep p x a c ≤ 2/3)
    (he : ∀ i, (x i a ^^ x i b) = (x i c ^^ x i d)) :
    ∃ (q : Ω × Bool → ℝ) (y : Ω × Bool → E → Bool),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, q (i,false) + q (i,true) = p i) ∧
      (∀ i e, e ≠ r → e ≠ s → y i e = x i.1 e) ∧
      (∀ i, (y i a ^^ y i b) = (y i r ^^ y i s)) ∧
      (∀ i, (y i c ^^ y i d) = (y i r ^^ y i s)) ∧
      sep q y r s = 2/3 ∧ sep q y a r = 2/3 ∧ sep q y c r = 2/3 ∧
      sep q y b r ≤ 2/3 ∧ sep q y d r ≤ 2/3 := by
  obtain ⟨q, hq, hm, hqa, hqc, hqb, hqd⟩ :=
    rate_extension p hp hp1 (fun i => x i a) (fun i => x i b)
      (fun i => x i c) (fun i => x i d) hab hac he
  let y := fun i : Ω × Bool => fun e : E =>
    if e = r then i.2 else if e = s then i.2 ^^ (x i.1 a ^^ x i.1 b) else x i.1 e
  have hold (i e) (her : e ≠ r) (hes : e ≠ s) : y i e = x i.1 e := by simp [y, her, hes]
  have hleft (i) : (y i a ^^ y i b) = (y i r ^^ y i s) := by
    rw [hold i a har has, hold i b hbr hbs]
    simp [y, Ne.symm hrs]
  have hsum : ∑ i, q i = 1 := by
    rw [Fintype.sum_prod_type, ← hp1]
    exact sum_congr rfl fun i _ => by rw [Fintype.sum_bool, add_comm, hm]
  refine ⟨q, y, hq, hsum, hm, hold, hleft, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← hleft, hold i c hcr hcs, hold i d hdr hds, hold i a har has, hold i b hbr hbs, he]
  · rw [← sep_xor hleft, sep_relay hm (fun i => hold i a har has) (fun i => hold i b hbr hbs)]
    exact hab
  · simpa [sep, y, har, has] using hqa
  · simpa [sep, y, hcr, hcs] using hqc
  · simpa [sep, y, hbr, hbs] using hqb
  · simpa [sep, y, hdr, hds] using hqd

#print axioms relay

end RailBridge.Paired
