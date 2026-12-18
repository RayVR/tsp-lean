import IntegralColumns
import ExtremeDirection
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Integer witnesses in a cone

Use the intersection of the cone and a unit box.
A strict linear inequality persists at some extreme point.
The active equations give an integer scale that depends only on the dimension.
-/

namespace FractionalCuts
open Finset Matrix Filter
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

private theorem extreme_rows_independent (D : Matrix I J ℤ) (b : I → ℤ)
    {w : J → ℝ}
    (h : w ∈ Set.extremePoints ℝ
      {x | ∀ i, (b i : ℝ) ≤ ∑ j, (D i j : ℝ) * x j}) :
    LinearIndependent ℝ (fun j => fun i :
      {i // (b i : ℝ) = ∑ k, (D i k : ℝ) * w k} => (D i j : ℝ)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro v hv
  have hz : v = 0 := by
    apply extreme_direction_zero h
    apply Filter.eventually_all.mpr
    intro i
    have hi : (b i : ℝ) ≤ ∑ j, (D i j : ℝ) * w j := h.1 i
    rcases hi.eq_or_lt with he | hl
    · have hc := congrFun hv ⟨i,he⟩
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hc
      filter_upwards [] with ε
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
      rw [he]
      have h0 : (∑ j, (D i j : ℝ) * (ε * v j)) = 0 := by
        calc
          _ = ε * ∑ j, v j * (D i j : ℝ) := by
            rw [mul_sum]
            exact sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hc,mul_zero]
      rw [h0,add_zero]
    have hc : ContinuousAt (fun ε : ℝ => ∑ j, (D i j : ℝ) * (w + ε • v) j) 0 := by
      fun_prop
    exact (continuousAt_const.eventually_lt hc (by simpa using hl)).mono fun _ hx => hx.le
  exact fun j => congrFun hz j

private theorem bounded_negative_vertex (D : Matrix I J ℤ) (b : I → ℤ)
    (hD : ∀ i j, |D i j| ≤ 1) (a : J → ℝ)
    (hbox : ∀ y : J → ℝ, (∀ i, (b i : ℝ) ≤ ∑ j, (D i j : ℝ) * y j) →
      y ∈ Set.Icc 0 1)
    (x : J → ℝ) (hx : ∀ i, (b i : ℝ) ≤ ∑ j, (D i j : ℝ) * x j)
    (ha : a ⬝ᵥ x < 0) :
    ∃ (d : ℕ) (p : J → ℕ), 0 < d ∧ d ≤ (Fintype.card J).factorial ∧
      (∀ i, d * (b i : ℝ) ≤ ∑ j, (D i j : ℝ) * p j) ∧
      (∀ j, p j ≤ d) ∧ (a ⬝ᵥ (fun j => (p j : ℝ))) < 0 := by
  classical
  let K := {y : J → ℝ | ∀ i, (b i : ℝ) ≤ ∑ j, (D i j : ℝ) * y j}
  have hK : IsCompact K := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun y hy => hbox y hy)
    simp only [K,Set.setOf_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le continuous_const (by fun_prop)
  have hconv : Convex ℝ K := by
    intro y hy z hz s t hs ht hst i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
    calc
      (b i : ℝ) = s * b i + t * b i := by rw [← add_mul,hst,one_mul]
      _ ≤ s * (∑ j, (D i j : ℝ) * y j) + t * (∑ j, (D i j : ℝ) * z j) :=
        add_le_add (mul_le_mul_of_nonneg_left (hy i) hs) (mul_le_mul_of_nonneg_left (hz i) ht)
      _ = _ := by
        simp only [mul_sum]
        congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  have hex : ∃ w ∈ Set.extremePoints ℝ K, a ⬝ᵥ w < 0 := by
    by_contra! h
    have hp : IsClosed {y : J → ℝ | 0 ≤ a ⬝ᵥ y} :=
      isClosed_le continuous_const (by unfold dotProduct; fun_prop)
    have hv : Convex ℝ {y : J → ℝ | 0 ≤ a ⬝ᵥ y} :=
      convex_halfSpace_ge (f := fun y => a ⬝ᵥ y)
        ⟨dotProduct_add a,fun c v => dotProduct_smul c a v⟩ 0
    have hc := closure_minimal (convexHull_min (fun y hy => h y hy) hv) hp
    rw [closure_convexHull_extremePoints hK hconv] at hc
    exact not_le_of_gt ha (hc hx)
  obtain ⟨w,hw,hneg⟩ := hex
  let R := {i // (b i : ℝ) = ∑ k, (D i k : ℝ) * w k}
  let A : Matrix R J ℤ := D.submatrix Subtype.val id
  have hwbox := hbox w hw.1
  have he : A.map (Int.cast : ℤ → ℝ) *ᵥ w = fun i : R => (b i.val : ℝ) :=
    funext fun i => i.property.symm
  obtain ⟨d,hd,hB,_,hint⟩ := integral_scale_of_independent A (fun i => b i.val) w
    hwbox.1 he (extreme_rows_independent D b hw) (fun i j => hD i j)
  choose p hp using hint
  refine ⟨d,p,hd,hB,?_,?_,?_⟩
  · intro i
    refine (mul_le_mul_of_nonneg_left (hw.1 i) (Nat.cast_nonneg d)).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [← hp]; ring
  · intro j
    exact Nat.cast_le (α := ℝ) |>.mp (by
      rw [← hp]
      exact mul_le_of_le_one_right (Nat.cast_nonneg d) (hwbox.2 j))
  · have hg : (fun j => (p j : ℝ)) = (d:ℝ) • w := funext fun j => (hp j).symm
    rw [hg,dotProduct_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hd) hneg

/-- A strict linear test on a nonnegative vector has an integer witness.
One dimension bound applies to all numbers of inequalities. -/
theorem bounded_negative (D : Matrix I J ℤ) (hD : ∀ i j, |D i j| ≤ 1)
    (a x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hcone : ∀ i, 0 ≤ ∑ j, (D i j : ℝ) * x j) (ha : a ⬝ᵥ x < 0) :
    ∃ p : J → ℕ, (∀ j, p j ≤ (Fintype.card J).factorial) ∧
      (∀ i, 0 ≤ ∑ j, (D i j : ℝ) * p j) ∧ a ⬝ᵥ (fun j => (p j : ℝ)) < 0 := by
  classical
  let B := 1 + ∑ j, x j
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => hx j)
  let A : Matrix (I ⊕ (J ⊕ J)) J ℤ := fun i j => match i with
    | .inl r => D r j
    | .inr (.inl s) => if j = s then 1 else 0
    | .inr (.inr s) => if j = s then -1 else 0
  let b : I ⊕ (J ⊕ J) → ℤ := fun i => match i with
    | .inr (.inr _) => -1
    | _ => 0
  have hA (i j) : |A i j| ≤ 1 := by
    rcases i with r | (s | s)
    · exact hD r j
    all_goals simp only [A]; split <;> norm_num
  have hb (y : J → ℝ) (hy : ∀ i, (b i : ℝ) ≤ ∑ j, (A i j : ℝ) * y j) :
      y ∈ Set.Icc 0 1 := by
    constructor
    · intro s
      simpa [A,b] using hy (.inr (.inl s))
    · intro s
      simpa [A,b] using hy (.inr (.inr s))
  have hh (i) : (b i : ℝ) ≤ ∑ j, (A i j : ℝ) * (B⁻¹ • x) j := by
    rcases i with r | (s | s)
    · change ((0:ℤ) : ℝ) ≤ (fun j => (D r j : ℝ)) ⬝ᵥ (B⁻¹ • x)
      rw [Int.cast_zero,dotProduct_smul,smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hB.le) (hcone r)
    · simpa [A,b] using mul_nonneg (inv_nonneg.mpr hB.le) (hx s)
    have hs : B⁻¹ * x s ≤ 1 := by
      rw [inv_mul_le_iff₀ hB,mul_one]
      exact (single_le_sum (fun j _ => hx j) (mem_univ s)).trans
        (le_add_of_nonneg_left zero_le_one)
    simpa [A,b] using hs
  have han : a ⬝ᵥ (B⁻¹ • x) < 0 := by
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by positivity) ha
  obtain ⟨d,p,_,hd,hi,hp,hcost⟩ := bounded_negative_vertex A b hA a hb _ hh han
  exact ⟨p,fun j => (hp j).trans hd,fun i => by simpa [A,b] using hi (.inl i),hcost⟩

#print axioms bounded_negative
end
end FractionalCuts
