import CyclicLift
import DirectedProjection
import HalfRounding
import MetricMaximum

/-!
# The metric on cyclic layers

A projection keeps one layer and sends the others to the root.
Use the sum of these costs. A tour must pay for each layer.
-/

namespace RailBridge.Layers

open Finset FractionalCuts CutObjectives TSPRealTours
noncomputable section

variable {V I : Type} [DecidableEq I] {r : V} {c : V → V → ℝ}

def project (r : V) (i : I) (p : I × V) : V :=
  if p.1 = i then p.2 else r

variable [Fintype I]

def price (r : V) (c : V → V → ℝ) (p q : I × V) : ℝ :=
  ∑ i, c (project r i p) (project r i q)

theorem price_eq (hd : ∀ a, c a a = 0) (r : V) (p q : I × V) :
    price r c p q = if p.1 = q.1 then c p.2 q.2 else c p.2 r + c r q.2 := by
  by_cases h : p.1 = q.1
  · rw [if_pos h,price,sum_eq_single_of_mem p.1 (mem_univ _)]
    · simp [project,h]
    · intro i _ hi
      simp [project,← h,hi.symm,hd]
  rw [if_neg h]
  have he (i : I) :
      c (project r i p) (project r i q) =
        (if p.1 = i then c p.2 r else 0) + (if q.1 = i then c r q.2 else 0) := by
    by_cases hp : p.1 = i
    · rw [← hp]
      simp [project,Ne.symm h]
    by_cases hq : q.1 = i <;> simp [project,hp,hq,hd]
  unfold price
  simp_rw [he, sum_add_distrib]
  simp

/-- The diameter of the new cost table is at most twice the original diameter. -/
theorem price_le (hd : ∀ a, c a a = 0) (hb : ∀ a b, 2 * c a b ≤ 1) (r : V) (p q : I × V) :
    price r c p q ≤ 1 := by
  rw [price_eq hd]
  split
  · linarith [hb p.2 q.2]
  linarith [hb p.2 r,hb r q.2]

private theorem price_path (r : V) (c : V → V → ℝ) (a : I × V) (l : List (I × V)) (b : I × V) :
    pathCost (price r c) a l b =
    ∑ i, pathCost (fun u v => c (project r i u) (project r i v)) a l b := by
  induction l generalizing a with
  | nil => rfl
  | cons u l ih => simp only [pathCost,ih,price,sum_add_distrib]

variable [DecidableEq V]

/-- A lower bound at the original root adds over all copies. -/
theorem price_lower {C : ℝ} (ht : ∀ a b d, c a d ≤ c a b + c b d)
    (hC : ∀ l, IsTour r l → C ≤ pathCost c r l r)
    {j : I} {l : List (I × V)} (hl : IsTour (j,r) l) :
    (Fintype.card I : ℝ) * C ≤ pathCost (price r c) (j,r) l (j,r) := by
  rw [price_path, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  have hp : Function.Surjective (project r i) := fun a => ⟨(i,a), by simp [project]⟩
  obtain ⟨q,hq,he⟩ := DirectedProjection.exists_shortcut_tour _ hp c ht hl
  have hr : project r i (j,r) = r := by simp [project]
  rw [hr] at hq he
  exact (hC q hq).trans he

variable [Fintype V]

/-- No layer pays for an edge of another copy. -/
theorem price_value (σ : Equiv.Perm I) (r : V) (S : Finset V) (x : V → V → ℝ)
    (hd : ∀ a, c a a = 0) :
    objective (price r c) (point σ r S x) = (Fintype.card I : ℝ) * objective c x := by
  have hp (i j : I) (a b) : project r j (pin σ r S i a b) = if i = j then a else r := by
    by_cases h : a = r <;> simp [pin,shift,project,h]
  have he (i : I) (a b : V) : price r c (pin σ r S i a b) (pin σ r S i b a) = c a b := by
    unfold price
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [hp]
    · intro j _ hj
      simp [hp,hj.symm,hd]
  rw [point_value]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

omit [Fintype V] in
/-- A positive integer metric after scaling, with an error of at most one per edge. -/
theorem integer_prices (k : ℕ)
    (hs : ∀ a b, c a b = c b a) (hd : ∀ a, c a a = 0)
    (hn : ∀ a b, 0 ≤ c a b) (ht : ∀ a b d, c a d ≤ c a b + c b d)
    (hb : ∀ a b, c a b ≤ 1) :
    ∃ f : V → V → ℕ, (∀ a b, f a b = f b a) ∧ (∀ a, f a a = 0) ∧
      (∀ a b, a ≠ b → 0 < f a b) ∧ (∀ a b d, f a d ≤ f a b + f b d) ∧
      (∀ a b, f a b ≤ k+1) ∧
      (∀ a b u v, (a = b ↔ u = v) → c a b = c u v → f a b = f u v) ∧
      ∀ a b, k * c a b ≤ (f a b : ℝ) ∧ (f a b : ℝ) ≤ k * c a b + 1 := by
  let f (a b : V) : ℕ := if a = b then 0 else ⌊(k:ℝ) * c a b⌋₊ + 1
  have h₁ (a b) : (k:ℝ) * c a b ≤ f a b := by
    by_cases h : a = b
    · simp [f,h,hd]
    · simp only [f,h,↓reduceIte,Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
  have h₂ (a b) : (f a b : ℝ) ≤ k * c a b + 1 := by
    by_cases h : a = b
    · simp [f,h,hd]
    · simp only [f,h,↓reduceIte,Nat.cast_add,Nat.cast_one]
      exact add_le_add_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hn a b))) _
  refine ⟨f,fun a b => by simp only [f,hs a b,eq_comm (a := a)],
    fun a => by simp [f],fun a b h => by simp [f,h],?_,?_,?_,fun a b => ⟨h₁ a b,h₂ a b⟩⟩
  · intro a b d
    by_cases hab : a = b
    · simp [hab,f]
    by_cases hbd : b = d
    · simp [hbd,f]
    have h₃ (a b) (h : a ≠ b) : (k:ℝ) * c a b < f a b := by
      simp only [f,h,↓reduceIte,Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hlt : (f a d : ℝ) < (f a b + f b d + 1 : ℕ) := by
      push_cast
      linarith [h₂ a d,h₃ a b hab,h₁ b d,
        mul_le_mul_of_nonneg_left (ht a b d) (Nat.cast_nonneg (α := ℝ) k)]
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  · intro a b
    have h := (h₂ a b).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hb a b) (Nat.cast_nonneg (α := ℝ) k)) 1)
    rw [mul_one] at h
    exact_mod_cast h
  · intro a b u v he hc
    simp only [f,he,hc]

/-- The cost increase from rounding is at most the number of cities. -/
theorem rounded_value {x : V → V → ℝ} (hx : SubtourFeasible x)
    {f : V → V → ℕ} {k : ℕ} (hf : ∀ a b, (f a b : ℝ) ≤ k * c a b + 1) :
    objective (fun a b => (f a b : ℝ)) x ≤ k * objective c x + Fintype.card V := by
  have h := HalfCuts.objective_mono hx hf
  rw [objective_add, objective_mul] at h
  have hone : objective (fun _ _ => 1) x = (Fintype.card V : ℝ) := by
    simpa using HalfCuts.objective_const hx 1
  rwa [hone] at h

#print axioms integer_prices
#print axioms rounded_value

#print axioms price_lower
#print axioms price_value
end
end RailBridge.Layers
