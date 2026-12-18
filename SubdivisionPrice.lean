import FractionalSubdivision
import ParityPrice
import Mathlib.Tactic

/-!
# A parity price after one subdivision

A dummy vertex converts sufficient low-price edge mass into an odd-cut certificate.
-/

namespace OddMatching
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

private def liftSet (S : Finset V) : Finset (Option V) := S.image some

private def dummyCost (c : V → V → ℕ) (d : V → ℕ) :
    Option V → Option V → ℕ
  | none, none => 0
  | none, some a => d a
  | some a, none => d a
  | some a, some b => c a b

private def dummyPotential (h : ℕ) (p : V → ℝ) : Option V → ℝ
  | none => (h : ℝ) / 2
  | some a => p a

omit [Fintype V] in
@[simp] private theorem mem_liftSet (S : Finset V) (a : V) :
    some a ∈ liftSet S ↔ a ∈ S := by
  simp [liftSet]

omit [Fintype V] in
@[simp] private theorem none_not_mem_liftSet (S : Finset V) : none ∉ liftSet S := by
  simp [liftSet]

omit [Fintype V] in
private theorem liftSet_card (S : Finset V) : (liftSet S).card = S.card := by
  rw [liftSet, card_image_of_injective _ (Option.some_injective V)]

omit [Fintype V] in
private theorem liftSet_inter_card (A B : Finset V) :
    (liftSet A ∩ liftSet B).card = (A ∩ B).card := by
  have heq : liftSet A ∩ liftSet B = liftSet (A ∩ B) := by
    ext a
    cases a <;> simp [liftSet]
  rw [heq, liftSet_card]

/-- A dummy vertex converts low-price edge mass into the rounded odd-cut bound. -/
theorem subdivision_round_small {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (c : V → V → ℕ) (hcs : ∀ a b, c a b = c b a) (hc0 : ∀ a, c a a = 0)
    (p : V → ℝ) (S : I → Finset V) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hprice : ∀ a b, a ≠ b →
      p a + p b + (∑ i, w i * delta (S i) a b) ≤ (c a b : ℝ))
    (D : Finset V) (hD : D.card ≤ 2)
    (hcard : Even (Fintype.card V + 1 + D.card))
    (hodd : ∀ i, Odd ((S i).card + (D ∩ S i).card))
    (h : ℕ) (d : V → ℕ)
    (hdummy : ∀ a,
      (h : ℝ) / 2 + p a + (∑ i, if a ∈ S i then w i else 0) ≤ (d a : ℝ))
    (hgood : 1 ≤ objective
      (fun a b => if d a + d b ≤ c a b + h then 1 else 0) x) :
    (⌈2 * (∑ v, p v) + 2 * (∑ i, w i)⌉ : ℝ) ≤
      objective (fun a b => (c a b : ℝ)) x := by
  let good := fun a b => d a + d b ≤ c a b + h
  let m := objective (fun a b => if good a b then 1 else 0) x
  let z := fun a b => if good a b then x a b / m else 0
  have hm : 1 ≤ m := by simpa [m, good] using hgood
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hgoodSymm (a b : V) : good a b ↔ good b a := by
    simp only [good]
    rw [hcs]
    omega
  have hzsymm (a b : V) : z a b = z b a := by
    simp only [z]
    rw [if_congr (hgoodSymm a b) rfl rfl, hx.symm]
  have hznonneg (a b : V) : 0 ≤ z a b := by
    simp only [z]
    split
    · exact div_nonneg (hx.nonneg _ _) hmpos.le
    · exact le_rfl
  have hzle (a b : V) : z a b ≤ x a b := by
    simp only [z]
    split
    · rw [div_le_iff₀ hmpos]
      nlinarith [hx.nonneg a b]
    · exact hx.nonneg a b
  have hmass : (∑ a, ∑ b, if good a b then x a b else 0) = 2 * m := by
    change _ = 2 * ((1 / 2 : ℝ) * ∑ a, ∑ b, (if good a b then 1 else 0) * x a b)
    simp only [ite_mul, one_mul, zero_mul]
    ring
  have hztotal : ∑ a, ∑ b, z a b = 2 := by
    simp only [z]
    have hterm (a b : V) :
        (if good a b then x a b / m else 0) = (if good a b then x a b else 0) / m := by
      split <;> simp_all
    simp_rw [hterm, div_eq_mul_inv]
    simp only [← Finset.sum_mul]
    rw [hmass]
    field_simp
  let y := FractionalCuts.subdivide x z
  have hy : SubtourFeasible y :=
    FractionalCuts.subdivide_feasible x z hx hzsymm hznonneg hzle hztotal
  let c' := dummyCost c d
  let p' := dummyPotential h p
  let S' := fun i => liftSet (S i)
  let D' := liftSet D
  have hc'symm (a b : Option V) : c' a b = c' b a := by
    cases a <;> cases b <;> simp [c', dummyCost, hcs]
  have hc'zero (a : Option V) : c' a a = 0 := by
    cases a <;> simp [c', dummyCost, hc0]
  have hprice' (a b : Option V) (hab : a ≠ b) :
      p' a + p' b + (∑ i, w i * delta (S' i) a b) ≤ (c' a b : ℝ) := by
    cases a with
    | none =>
        cases b with
        | none => exact (hab rfl).elim
        | some b =>
            simpa [p', dummyPotential, c', dummyCost, S', delta] using hdummy b
    | some a =>
        cases b with
        | none =>
            simpa [p', dummyPotential, c', dummyCost, S', delta, add_comm, add_left_comm,
              add_assoc] using hdummy a
        | some b =>
            have hab' : a ≠ b := by simpa using hab
            simpa [p', dummyPotential, c', dummyCost, S', delta, liftSet] using
              hprice a b hab'
  have hDcard : D'.card ≤ 2 := by
    simpa [D', liftSet_card] using hD
  have htotalCard : Even (Fintype.card (Option V) + D'.card) := by
    simpa [D', liftSet_card, Nat.add_assoc] using hcard
  have hodd' (i : I) : Odd ((S' i).card + (D' ∩ S' i).card) := by
    simpa [S', D', liftSet_card, liftSet_inter_card] using hodd i
  have hround := round_small hy c' hc'symm hc'zero p' S' w hw hprice'
    D' hDcard htotalCard hodd'
  have hpSum : (∑ a, p' a) = (h : ℝ) / 2 + ∑ a, p a := by
    rw [Fintype.sum_option]
    rfl
  rw [hpSum] at hround
  have hobj := FractionalCuts.objective_subdivide x z hzsymm
    (fun a b => (c' a b : ℝ)) (fun a b =>
      congrArg (fun n : ℕ => (n : ℝ)) (hc'symm a b))
  have hobj' : objective (fun a b => (c' a b : ℝ)) y =
      objective (fun a b => (c a b : ℝ)) x +
        objective (fun a b => (d a : ℝ) + d b - c a b) z := by
    simpa [c', dummyCost] using hobj
  have herror : objective
      (fun a b => (d a : ℝ) + d b - c a b) z ≤ (h : ℝ) := by
    unfold objective
    have hterm (a b : V) :
        ((d a : ℝ) + d b - c a b) * z a b ≤ (h : ℝ) * z a b := by
      by_cases hg : good a b
      · have hg' : (d a : ℝ) + d b ≤ c a b + h := by exact_mod_cast hg
        exact mul_le_mul_of_nonneg_right (by linarith) (hznonneg a b)
      · simp [z, hg]
    calc
      (1 / 2 : ℝ) * ∑ a, ∑ b, ((d a : ℝ) + d b - c a b) * z a b ≤
          (1 / 2 : ℝ) * ∑ a, ∑ b, (h : ℝ) * z a b := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun b _ => hterm a b
      _ = h := by
        have hsum : (∑ a, ∑ b, (h : ℝ) * z a b) =
            (h : ℝ) * (∑ a, ∑ b, z a b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
        rw [hsum, hztotal]
        ring
  have hins : 2 * ((h : ℝ) / 2 + ∑ v, p v) + 2 * ∑ i, w i =
      (2 * (∑ v, p v) + 2 * ∑ i, w i) + h := by ring
  rw [hins] at hround
  rw [Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast] at hround
  rw [hobj'] at hround
  linarith

#print axioms subdivision_round_small

end
end OddMatching
