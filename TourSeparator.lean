import BoundedNegative
import PackingBound

/-!
# Bounded integer metric tests for the tour hull

The test matrix has one binary row for each tour and one column for each ordered edge.
One more column gives the separation threshold.
A constant shift of each off-diagonal cost preserves a strict gap at degree two.
-/

namespace FractionalCuts
open Finset CutObjectives TSPRealTours TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def testRow (x : V → V → ℝ) : Option (V × V) → ℝ
  | none => -1
  | some (a,b) => x a b

omit [DecidableEq V] in
private theorem shift_test (x : V → V → ℝ) (hr : ∀ a, ∑ b, x a b = 2)
    (c : V → V → ℝ) (B t : ℝ) :
    testRow x ⬝ᵥ (fun j => match j with
      | none => 2*t + 2*B*Fintype.card V
      | some (a,b) => c a b + B) = 2 * (objective c x - t) := by
  unfold dotProduct objective
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [testRow,mul_add,sum_add_distrib,← sum_mul,hr,sum_const,card_univ,nsmul_eq_mul]
  simp_rw [mul_comm (x _ _) (c _ _)]
  ring

private theorem bounded_separator (r : V) {x : V → V → ℝ}
    (hs : ∀ a b, x a b = x b a) (hr : ∀ a, ∑ b, x a b = 2)
    (hnot : x ∉ convexHull ℝ (points r)) :
    ∃ p : Option (V × V) → ℕ,
      (∀ j, p j ≤ (Fintype.card V ^ 2 + 1).factorial) ∧
      ∀ y ∈ points r,
        testRow x ⬝ᵥ (fun j => (p j : ℝ)) < testRow y ⬝ᵥ (fun j => (p j : ℝ)) := by
  classical
  obtain ⟨f,t,ht,hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (points r))
    (points_finite r).isCompact_convexHull.isClosed hnot
  obtain ⟨c,_,hf⟩ := cost_of_linear f
  let B := |t| + ∑ a, ∑ b, |c a b|
  let w : Option (V × V) → ℝ := fun j => match j with
    | none => 2*t + 2*B*Fintype.card V
    | some (a,b) => c a b + B
  have hw : ∀ j, 0 ≤ w j := by
    rintro (_ | ⟨a,b⟩)
    · have hn : (1:ℝ) ≤ Fintype.card V := by
        exact_mod_cast (Fintype.card_pos_iff.mpr ⟨r⟩ : 0 < Fintype.card V)
      have hb : |t| ≤ B := le_add_of_nonneg_right
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      have hB := (abs_nonneg _).trans hb
      change 0 ≤ 2*t + 2*B*Fintype.card V
      nlinarith [neg_le_abs t]
    · have hb : |c a b| ≤ B := calc
        _ ≤ ∑ j, |c a j| :=
          single_le_sum (f := fun j => |c a j|) (fun _ _ => abs_nonneg _) (mem_univ b)
        _ ≤ ∑ i, ∑ j, |c i j| :=
          single_le_sum (f := fun i => ∑ j, |c i j|)
            (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
        _ ≤ B := le_add_of_nonneg_left (abs_nonneg t)
      change 0 ≤ c a b + B
      linarith [neg_le_abs (c a b)]
  letI := (points_finite r).fintype
  let D : Matrix (points r) (Option (V × V)) ℤ := fun y j => match j with
    | none => -1
    | some (a,b) => if y.val a b = 0 then 0 else 1
  have hD (y j) : |D y j| ≤ 1 := by
    rcases j with _ | ⟨a,b⟩
    · norm_num [D]
    simp only [D]
    split <;> norm_num
  have he (y : points r) (j) : (D y j : ℝ) = testRow y.val j := by
    rcases j with _ | ⟨a,b⟩
    · norm_num [D,testRow]
    rcases y.property.2.1 a b with h | h <;> norm_num [D,testRow,h]
  have hcone (y : points r) : 0 ≤ ∑ j, (D y j : ℝ) * w j := by
    simp_rw [he]
    change 0 ≤ testRow y.val ⬝ᵥ w
    unfold w
    rw [shift_test y.val y.property.1.row_sum, hf y.val y.property.1.symm]
    linarith [hsep y.val (subset_convexHull ℝ _ y.property)]
  have hneg : testRow x ⬝ᵥ w < 0 := by
    unfold w
    rw [shift_test x hr,hf x hs]
    linarith
  obtain ⟨p,hp,hpos,hpneg⟩ := bounded_negative D hD (testRow x) w hw hcone hneg
  refine ⟨p,fun j => by simpa [pow_two] using hp j,fun y hy => hpneg.trans_le ?_⟩
  have hi := hpos ⟨y,hy⟩
  simp_rw [he] at hi
  exact hi

private def edgePrices (p : Option (V × V) → ℕ) (M : ℕ) (a b : V) :=
  if a = b then 0 else M + p (some (a,b)) + p (some (b,a))

private theorem price_test (p : Option (V × V) → ℕ) (M : ℕ)
    (x : V → V → ℝ) (hs : ∀ a b, x a b = x b a)
    (hd : ∀ a, x a a = 0) (hr : ∀ a, ∑ b, x a b = 2) :
    objective (fun a b => (edgePrices p M a b : ℝ)) x =
      M * Fintype.card V + p none + testRow x ⬝ᵥ (fun j => (p j : ℝ)) := by
  have hterm (a b : V) :
      (edgePrices p M a b : ℝ) * x a b =
      M * x a b + x a b * p (some (a,b)) + x b a * p (some (b,a)) := by
    by_cases h : a = b
    · subst b
      simp [hd]
    simp only [edgePrices,if_neg h,Nat.cast_add,hs a b]
    ring
  unfold objective dotProduct
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [testRow,hterm,sum_add_distrib,← mul_sum,hr,sum_const,card_univ,nsmul_eq_mul]
  rw [sum_comm (f := fun a b => x b a * p (some (b,a)))]
  ring

/-- The relative spread of the integer prices can be arbitrarily small. -/
theorem tour_hull_iff_integer_metrics (hn : 3 ≤ Fintype.card V) (r : V)
    {x : V → V → ℝ} (hs : ∀ a b, x a b = x b a) (hd : ∀ a, x a a = 0)
    (hr : ∀ a, ∑ b, x a b = 2) (k : ℕ) :
    let F := (Fintype.card V ^ 2 + 1).factorial
    let M := (k+1)*(2*F) + 1
    x ∈ convexHull ℝ (points r) ↔
      ∀ c : V → V → ℕ, (∀ a, c a a = 0) → (∀ a b, c a b = c b a) →
        (∀ a b d, c a d ≤ c a b + c b d) →
        (∀ a b, a ≠ b → M ≤ c a b ∧ c a b ≤ M+2*F) →
        ∃ l, IsTour r l ∧ pathCost (fun a b => (c a b : ℝ)) r l r ≤
          objective (fun a b => (c a b : ℝ)) x := by
  intro F M
  refine ⟨fun h c _ hc _ _ => tour_at_most_average h _ (fun a b => by rw [hc]),?_⟩
  intro h
  by_contra ho
  obtain ⟨p,hp,hsep⟩ := bounded_separator r hs hr ho
  have hM : 2 * F < M := by unfold M; nlinarith
  have hpos (a b : V) (hab : a ≠ b) :
      M ≤ edgePrices p M a b ∧ edgePrices p M a b ≤ M+2*F := by
    have h1 : p (some (a,b)) ≤ F := hp _
    have h2 : p (some (b,a)) ≤ F := hp _
    rw [edgePrices, if_neg hab]
    omega
  have hdiag (a : V) : edgePrices p M a a = 0 := by simp [edgePrices]
  have hsym (a b : V) : edgePrices p M a b = edgePrices p M b a := by
    by_cases he : a = b
    · rw [he]
    simp only [edgePrices,if_neg he,if_neg (Ne.symm he)]
    omega
  have htri (a b d : V) : edgePrices p M a d ≤ edgePrices p M a b + edgePrices p M b d := by
    by_cases e : a = d
    · simp [e,hdiag]
    by_cases f : a = b
    · simp [f,hdiag]
    by_cases g : b = d
    · simp [g,hdiag]
    have := (hpos a d e).2
    have := (hpos a b f).1
    have := (hpos b d g).1
    omega
  obtain ⟨l,hl,hcost⟩ := h _ hdiag hsym htri hpos
  obtain ⟨y,hy,he⟩ := mem_of_tour hn hl
  rw [← he _ (fun a b => by rw [hsym]),price_test p M y hy.1.symm hy.1.diag_zero
    hy.1.row_sum,price_test p M x hs hd hr] at hcost
  exact (not_le_of_gt (add_lt_add_left (hsep y hy) _)) hcost

#print axioms tour_hull_iff_integer_metrics
end
end FractionalCuts
