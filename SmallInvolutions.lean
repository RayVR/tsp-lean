import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic

namespace SmallInvolutions

def center {D : ℕ} (i : Fin D) : ℤ := 3 * (i.1 + 1)

lemma center_ge_three {D : ℕ} (i : Fin D) : 3 ≤ center i := by
  simp [center]

lemma center_separated {D : ℕ} {i j : Fin D} (hij : i ≠ j) :
    3 ≤ |center i - center j| := by
  have hlt : i.1 < j.1 ∨ j.1 < i.1 :=
    lt_or_gt_of_ne (Fin.val_injective.ne hij)
  rcases hlt with hlt | hlt
  · rw [abs_of_nonpos]
    · simp [center]
      omega
    · simp [center]
      omega
  · rw [abs_of_nonneg]
    · simp [center]
      omega
    · simp [center]
      omega

def step (a : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (a * p.1 + (1 - a * a) * p.2, p.1 - a * p.2)

def Near (a : ℤ) (p : ℤ × ℤ) : Prop :=
  p.2 ≠ 0 ∧ |p.1 - a * p.2| ≤ |p.2|

lemma near_first (a : ℤ) (ha : 3 ≤ a) : Near a (step a (0, 1)) := by
  constructor
  · simp [step]
    omega
  · change |(a * 0 + (1 - a * a) * 1) - a * (0 - a * 1)| ≤ |0 - a * 1|
    have ha0 : 0 ≤ a := by omega
    rw [show (a * 0 + (1 - a * a) * 1) - a * (0 - a * 1) = 1 by ring]
    simp [abs_of_nonneg ha0]
    omega

lemma near_step {a b : ℤ} {p : ℤ × ℤ} (hab : 3 ≤ |a - b|)
    (hp : Near b p) : Near a (step a p) := by
  rcases p with ⟨u, v⟩
  have htri : |(a - b) * v| ≤ |u - b * v| + |u - a * v| := by
    rw [show (a - b) * v = (u - b * v) - (u - a * v) by ring]
    exact abs_sub _ _
  have hmul : 3 * |v| ≤ |(a - b) * v| := by
    rw [abs_mul]
    nlinarith [abs_nonneg v]
  have hfar : 2 * |v| ≤ |u - a * v| := by
    nlinarith [hp.2]
  have hne : u - a * v ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero] at hfar
    have habsv : 0 ≤ |v| := abs_nonneg v
    have hv : v = 0 := abs_eq_zero.mp (by omega)
    exact hp.1 hv
  constructor
  · exact hne
  · change |(a * u + (1 - a * a) * v) - a * (u - a * v)| ≤ |u - a * v|
    rw [show (a * u + (1 - a * a) * v) - a * (u - a * v) = v by ring]
    have habsv : 0 ≤ |v| := abs_nonneg v
    omega

def eval {D : ℕ} : List (Fin D) → ℤ × ℤ
  | [] => (0, 1)
  | i :: l => step (center i) (eval l)

lemma eval_near {D : ℕ} {i : Fin D} {l : List (Fin D)}
    (hchain : (i :: l).Chain' (· ≠ ·)) : Near (center i) (eval (i :: l)) := by
  induction l generalizing i with
  | nil =>
      exact near_first (center i) (center_ge_three i)
  | cons j l ih =>
      rw [List.chain'_cons] at hchain
      exact near_step (center_separated hchain.1) (ih hchain.2)

lemma eval_fst_ne_zero {D : ℕ} {i : Fin D} {l : List (Fin D)}
    (hchain : (i :: l).Chain' (· ≠ ·)) : (eval (i :: l)).1 ≠ 0 := by
  have hnear := eval_near hchain
  rcases hnear with ⟨hvne, hbound⟩
  intro hzero
  have hcenter := center_ge_three i
  rw [hzero, zero_sub, abs_neg, abs_mul] at hbound
  have hvpos : 0 < |(eval (i :: l)).2| :=
    (abs_pos.mpr hvne)
  have hcenterAbs : |center i| = center i := abs_of_nonneg (by omega)
  rw [hcenterAbs] at hbound
  nlinarith

def scale (D : ℕ) : ℕ := 2 * (3 * (D + 1) + 1) ^ 2

lemma center_natAbs_le {D : ℕ} (i : Fin D) :
    (center i).natAbs ≤ 3 * (D + 1) := by
  simp [center]
  omega

private lemma step_bound {D : ℕ} {a u v : ℤ} {M : ℕ}
    (ha : a.natAbs ≤ 3 * (D + 1)) (hu : u.natAbs ≤ M) (hv : v.natAbs ≤ M) :
    (step a (u, v)).1.natAbs ≤ scale D * M ∧
      (step a (u, v)).2.natAbs ≤ scale D * M := by
  have hcoeff : (1 - a * a).natAbs ≤ 1 + (3 * (D + 1)) ^ 2 := by
    calc
      (1 - a * a).natAbs ≤ (1 : ℤ).natAbs + (a * a).natAbs :=
        Int.natAbs_sub_le _ _
      _ = 1 + a.natAbs ^ 2 := by simp [Int.natAbs_mul, pow_two]
      _ ≤ 1 + (3 * (D + 1)) ^ 2 :=
        Nat.add_le_add_left (Nat.pow_le_pow_left ha 2) 1
  constructor
  · change (a * u + (1 - a * a) * v).natAbs ≤ scale D * M
    calc
      (a * u + (1 - a * a) * v).natAbs
          ≤ (a * u).natAbs + ((1 - a * a) * v).natAbs := Int.natAbs_add_le _ _
      _ = a.natAbs * u.natAbs + (1 - a * a).natAbs * v.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ (3 * (D + 1)) * M + (1 + (3 * (D + 1)) ^ 2) * M := by
        exact Nat.add_le_add (Nat.mul_le_mul ha hu) (Nat.mul_le_mul hcoeff hv)
      _ ≤ scale D * M := by
        simp only [scale, pow_two]
        nlinarith
  · change (u - a * v).natAbs ≤ scale D * M
    calc
      (u - a * v).natAbs ≤ u.natAbs + (a * v).natAbs := Int.natAbs_sub_le _ _
      _ = u.natAbs + a.natAbs * v.natAbs := by rw [Int.natAbs_mul]
      _ ≤ M + (3 * (D + 1)) * M := Nat.add_le_add hu (Nat.mul_le_mul ha hv)
      _ ≤ scale D * M := by
        simp only [scale, pow_two]
        nlinarith

lemma eval_bound {D : ℕ} (l : List (Fin D)) :
    (eval l).1.natAbs ≤ scale D ^ l.length ∧
      (eval l).2.natAbs ≤ scale D ^ l.length := by
  induction l with
  | nil => simp [eval]
  | cons i l ih =>
      have h := step_bound (center_natAbs_le i) ih.1 ih.2
      simpa [eval, pow_succ, Nat.mul_comm] using h

def modulus (D R : ℕ) : ℕ := 2 * scale D ^ R + 1

instance modulus_neZero (D R : ℕ) : NeZero (modulus D R) :=
  ⟨by simp [modulus]⟩

lemma eval_fst_natAbs_lt_modulus {D R : ℕ} {l : List (Fin D)}
    (hlength : l.length ≤ R) : (eval l).1.natAbs < modulus D R := by
  have hscale : 0 < scale D := by simp [scale]
  have hpow := Nat.pow_le_pow_right hscale hlength
  have heval := (eval_bound l).1
  simp only [modulus]
  omega

#print axioms eval_fst_ne_zero
#print axioms eval_fst_natAbs_lt_modulus

def mobius {A : Type} [CommRing A] (a : A) : Matrix (Fin 2) (Fin 2) A :=
  ![![a, 1 - a * a], ![1, -a]]

lemma mobius_sq {A : Type} [CommRing A] (a : A) : mobius a * mobius a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mobius, Matrix.mul_apply]
  ring

def baseGenerator (D R : ℕ) (i : Fin D) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod (modulus D R)) :=
  { val := mobius (center i : ZMod (modulus D R))
    inv := mobius (center i : ZMod (modulus D R))
    val_inv := mobius_sq _
    inv_val := mobius_sq _ }

lemma baseGenerator_sq (D R : ℕ) (i : Fin D) :
    baseGenerator D R i * baseGenerator D R i = 1 := by
  apply Units.ext
  exact mobius_sq _

private lemma prod_baseGenerator_col (D R : ℕ) (l : List (Fin D)) :
    (((l.map (baseGenerator D R)).prod :
        Matrix.GeneralLinearGroup (Fin 2) (ZMod (modulus D R))) :
          Matrix (Fin 2) (Fin 2) (ZMod (modulus D R))) 0 1 = (eval l).1 ∧
    (((l.map (baseGenerator D R)).prod :
        Matrix.GeneralLinearGroup (Fin 2) (ZMod (modulus D R))) :
          Matrix (Fin 2) (Fin 2) (ZMod (modulus D R))) 1 1 = (eval l).2 := by
  induction l with
  | nil => simp [eval]
  | cons i l ih =>
      constructor
      · simp only [List.map_cons, List.prod_cons, Units.val_mul, Matrix.mul_apply]
        simp [baseGenerator, mobius, eval, step, ih.1, ih.2, sub_eq_add_neg]
      · simp only [List.map_cons, List.prod_cons, Units.val_mul, Matrix.mul_apply]
        simp [baseGenerator, mobius, eval, step, ih.1, ih.2, sub_eq_add_neg]

private lemma intCast_eval_fst_ne_zero {D R : ℕ} {i : Fin D} {l : List (Fin D)}
    (hchain : (i :: l).Chain' (· ≠ ·)) (hlength : (i :: l).length ≤ R) :
    ((eval (i :: l)).1 : ZMod (modulus D R)) ≠ 0 := by
  intro hzero
  have hdiv : (modulus D R : ℤ) ∣ (eval (i :: l)).1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have hdivNat : modulus D R ∣ (eval (i :: l)).1.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hdiv
    simpa using h
  have hpos : 0 < (eval (i :: l)).1.natAbs :=
    Int.natAbs_pos.mpr (eval_fst_ne_zero hchain)
  have hle := Nat.le_of_dvd hpos hdivNat
  have hlt := eval_fst_natAbs_lt_modulus hlength
  omega

lemma baseGenerator_no_short_relation {D R : ℕ} {l : List (Fin D)}
    (hchain : l.Chain' (· ≠ ·)) (hne : l ≠ []) (hlength : l.length ≤ R) :
    (l.map (baseGenerator D R)).prod ≠ 1 := by
  intro hprod
  rcases l with _ | ⟨i, l⟩
  · exact hne rfl
  · have hcol := (prod_baseGenerator_col D R (i :: l)).1
    rw [hprod] at hcol
    have hzero : ((eval (i :: l)).1 : ZMod (modulus D R)) = 0 := by
      simpa using hcol.symm
    exact intCast_eval_fst_ne_zero hchain hlength hzero

abbrev Group (D R : ℕ) :=
  Subgroup.closure (Set.range (baseGenerator D R))

noncomputable instance (D R : ℕ) : Fintype (Group D R) := Fintype.ofFinite _

def generator (D R : ℕ) (i : Fin D) : Group D R :=
  ⟨baseGenerator D R i, Subgroup.subset_closure ⟨i, rfl⟩⟩

lemma generator_sq (D R : ℕ) (i : Fin D) :
    generator D R i * generator D R i = 1 := by
  apply Subtype.ext
  exact baseGenerator_sq D R i

lemma generators_span (D R : ℕ) :
    Subgroup.closure (Set.range (generator D R)) = ⊤ := by
  apply top_unique
  rintro ⟨x, hx⟩ -
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact Subgroup.subset_closure ⟨i, rfl⟩
  | one => exact Subgroup.one_mem _
  | mul x y hx hy hxm hym => exact Subgroup.mul_mem _ hxm hym
  | inv x hx hxm => exact Subgroup.inv_mem _ hxm

lemma no_short_relation {D R : ℕ} {l : List (Fin D)}
    (hchain : l.Chain' (· ≠ ·)) (hne : l ≠ []) (hlength : l.length ≤ R) :
    (l.map (generator D R)).prod ≠ 1 := by
  intro hprod
  apply baseGenerator_no_short_relation hchain hne hlength
  have h := congrArg
    (fun x : Group D R =>
      (x : Matrix.GeneralLinearGroup (Fin 2) (ZMod (modulus D R)))) hprod
  simpa [generator] using h

theorem card_group_le (D R : ℕ) :
    Fintype.card (Group D R) ≤ modulus D R ^ 4 := by
  calc
    Fintype.card (Group D R)
        ≤ Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod (modulus D R))) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod (modulus D R))) :=
      Fintype.card_le_of_injective Units.val Units.ext
    _ = modulus D R ^ 4 := by
      simp [Matrix, ZMod.card, pow_succ, Nat.mul_assoc]

theorem card_group_exp_le (D R : ℕ) :
    Fintype.card (Group D R) ≤ (6 * (D + 1)) ^ (8 * (R + 1)) := by
  let b := 6 * (D + 1)
  have hb : 0 < b := by simp [b]
  have hscale : scale D ≤ b ^ 2 := by
    simp only [scale, b, pow_two]
    nlinarith
  have hscalePow : scale D ^ R ≤ b ^ (2 * R) := by
    have h := Nat.pow_le_pow_left hscale R
    simpa [pow_mul] using h
  have hbpow : 0 < b ^ (2 * R) := pow_pos hb _
  have hmodulus : modulus D R ≤ b ^ (2 * (R + 1)) := by
    rw [show b ^ (2 * (R + 1)) = b ^ (2 * R) * b ^ 2 by
      rw [show 2 * (R + 1) = 2 * R + 2 by omega, pow_add]]
    simp only [modulus]
    have hb2 : 3 ≤ b ^ 2 := by
      simp only [b, pow_two]
      nlinarith
    nlinarith
  calc
    Fintype.card (Group D R) ≤ modulus D R ^ 4 := card_group_le D R
    _ ≤ (b ^ (2 * (R + 1))) ^ 4 := Nat.pow_le_pow_left hmodulus 4
    _ = (6 * (D + 1)) ^ (8 * (R + 1)) := by
      rw [← pow_mul]
      congr 1
      omega

#print axioms baseGenerator_sq
#print axioms baseGenerator_no_short_relation
#print axioms generator_sq
#print axioms generators_span
#print axioms no_short_relation
#print axioms card_group_le
#print axioms card_group_exp_le

end SmallInvolutions
