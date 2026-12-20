import ThreeParity
import PairBase

/-!
# A triangle on three ports

Edge `j` has the two ports different from `j` as its endpoints.
-/

namespace RailBridge.Seam
open Finset Paired

variable {L E : Type}

/-- Complete the shore with a triangle. -/
def cap (a : E → L × L) (u : Fin 3 → L) : E ⊕ Fin 3 → L × L :=
  Sum.elim a (fun k => (u (k + 1), u (k + 2)))

/-- Index of the edge with the minority color on a nonconstant triangle. -/
def third (x : Fin 3 → Bool) : Fin 3 :=
  if x 1 = x 2 then 0 else if x 2 = x 0 then 1 else 2

/-- Use the color of the minority edge for the connection on this shore. -/
def align (c : Bool) (x : E ⊕ Fin 3 → Bool) (e : E) : Bool :=
  (x (.inl e) ^^ x (.inr (third (x ∘ Sum.inr)))) ^^ c

end RailBridge.Seam

/-!
# Third port rates on a triangle cap

The sum of the three pair differences on a triangle is two or less.
When each pair has a separation rate of two thirds, no positive state is constant.
Then each port is the third port with a total weight of one third.
-/

namespace RailBridge.Seam
open Finset Paired

private def triDiff (x : Fin 3 → Bool) (k : Fin 3) : ℕ :=
  if x (k + 1) = x (k + 2) then 0 else 1

private def triSum (x : Fin 3 → Bool) : ℕ :=
  ∑ k : Fin 3, triDiff x k

private lemma triSum_le : ∀ x : Fin 3 → Bool, triSum x ≤ 2 := by decide

private lemma triSum_nonconst : ∀ {x : Fin 3 → Bool}, triSum x = 2 →
    ∃ a b : Fin 3, x a ≠ x b := by decide

private lemma triDiff_add_third : ∀ {x : Fin 3 → Bool}, triSum x = 2 → ∀ k,
    triDiff x k + (if third x = k then 1 else 0) = 1 := by decide

private lemma diff_eq_cast (x : Fin 3 → Bool) (k : Fin 3) :
    diff (x (k + 1)) (x (k + 2)) = (triDiff x k : ℝ) := by
  unfold diff triDiff
  split_ifs <;> simp

variable {I E : Type} [Fintype I]

/-- Each positive state is not constant, and each port is the third port with total weight one third. -/
theorem third_uniform {p : I → ℝ} (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (X : I → E ⊕ Fin 3 → Bool)
    (hd : ∀ k : Fin 3, sep p X (.inr (k+1)) (.inr (k+2)) = 2/3) :
    (∀ i, ∃ a b : Fin 3, X i (.inr a) ≠ X i (.inr b)) ∧
      ∀ k, (∑ i, if third (X i ∘ Sum.inr) = k then p i else 0) = 1/3 := by
  have hle : ∀ i : I, p i * (triSum (X i ∘ Sum.inr) : ℝ) ≤ p i * 2 := fun i =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast triSum_le (X i ∘ Sum.inr)) (le_of_lt (hp i))
  have hsum : (∑ i, p i * (triSum (X i ∘ Sum.inr) : ℝ)) = ∑ i, p i * 2 := by
    calc ∑ i, p i * (triSum (X i ∘ Sum.inr) : ℝ)
        = ∑ i, ∑ k : Fin 3, p i * diff (X i (.inr (k + 1))) (X i (.inr (k + 2))) := by
          refine sum_congr rfl fun i _ => ?_
          rw [triSum, Nat.cast_sum, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [← diff_eq_cast (X i ∘ Sum.inr) k]
          rfl
      _ = ∑ k : Fin 3, sep p X (.inr (k + 1)) (.inr (k + 2)) := by
          rw [sum_comm]
          rfl
      _ = 2 := by
          simp_rw [hd]
          norm_num [Fin.sum_univ_three]
      _ = ∑ i, p i * 2 := by
          rw [← sum_mul, hp1, one_mul]
  have heq : ∀ i : I, triSum (X i ∘ Sum.inr) = 2 := fun i => by
    have hmul : p i * (triSum (X i ∘ Sum.inr) : ℝ) = p i * 2 :=
      (sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (mem_univ i)
    have hreal : (triSum (X i ∘ Sum.inr) : ℝ) = ((2 : ℕ) : ℝ) := by
      simpa using mul_left_cancel₀ (ne_of_gt (hp i)) hmul
    exact Nat.cast_injective hreal
  refine ⟨fun i => triSum_nonconst (heq i), fun k => ?_⟩
  have hterm : ∀ i : I,
      (if third (X i ∘ Sum.inr) = k then p i else 0) =
        p i - p i * diff (X i (.inr (k + 1))) (X i (.inr (k + 2))) := fun i => by
    have h1 : (triDiff (X i ∘ Sum.inr) k : ℝ) +
        (if third (X i ∘ Sum.inr) = k then (1 : ℝ) else 0) = 1 := by
      exact_mod_cast triDiff_add_third (heq i) k
    have hdiff : diff (X i (.inr (k + 1))) (X i (.inr (k + 2))) =
        1 - (if third (X i ∘ Sum.inr) = k then (1 : ℝ) else 0) := by
      have h0 : diff (X i (.inr (k + 1))) (X i (.inr (k + 2))) =
          (triDiff (X i ∘ Sum.inr) k : ℝ) := diff_eq_cast (X i ∘ Sum.inr) k
      linarith
    rw [hdiff]
    split_ifs <;> ring
  calc (∑ i, if third (X i ∘ Sum.inr) = k then p i else 0)
      = ∑ i, (p i - p i * diff (X i (.inr (k + 1))) (X i (.inr (k + 2)))) :=
        sum_congr rfl fun i _ => hterm i
    _ = (∑ i, p i) - sep p X (.inr (k + 1)) (.inr (k + 2)) := by
        rw [sum_sub_distrib]
        rfl
    _ = 1 / 3 := by
        rw [hp1, hd k]
        norm_num

#print axioms third_uniform
end RailBridge.Seam

/-!
# Odd parity on a shore with a triangle cap

An `EvenState` on `cap a u` gives `OddPair` on `a` for each color.
-/

namespace RailBridge.Seam
open Finset Paired

variable {L E : Type} [Fintype E]

private lemma tri_sum : ∀ (t : Fin 3 → Bool), (∃ i j : Fin 3, t i ≠ t j) →
    ∀ (b : Bool) (w : Fin 3 → ZMod 2),
    (∑ k : Fin 3, if t k = b then w (k + 1) + w (k + 2) else 0) =
      ∑ j ∈ univ.erase (third t), w j := by decide

/-- An `EvenState` on `cap a u` gives `OddPair` at the `third` port for each color. -/
theorem align_odd {a : E → L × L} {u : Fin 3 → L} {x : E ⊕ Fin 3 → Bool}
    (he : ∀ d, EvenState (cap a u) (color x d))
    (h : ∃ i j : Fin 3, x (.inr i) ≠ x (.inr j)) (c d : Bool) :
    OddPair a u (third (x ∘ Sum.inr)) (color (align c x) d) := by
  intro f
  let t : Fin 3 → Bool := x ∘ Sum.inr
  let b : Bool := (t (third t) ^^ c) ^^ d
  have hxor : ∀ p q r s : Bool, ((p ^^ q) ^^ r) = s ↔ p = ((q ^^ r) ^^ s) := by decide
  have hcol : color (align c x) d = univ.filter fun e : E => x (.inl e) = b := by
    ext e
    simp only [color, align, mem_filter, mem_univ, true_and]
    exact hxor (x (.inl e)) (t (third t)) c d
  have hsum := he b f
  rw [color, sum_filter, Fintype.sum_sum_type] at hsum
  have hleft :
      (∑ e : E, if x (.inl e) = b then f (cap a u (.inl e)).1 + f (cap a u (.inl e)).2 else 0) =
        ∑ e ∈ color (align c x) d, (f (a e).1 + f (a e).2) := by
    rw [hcol, sum_filter]
    rfl
  have hright :
      (∑ k : Fin 3,
          if x (.inr k) = b then f (cap a u (.inr k)).1 + f (cap a u (.inr k)).2 else 0) =
        ∑ j ∈ univ.erase (third t), f (u j) :=
    tri_sum t h b (fun j => f (u j))
  rw [hleft, hright] at hsum
  have hz : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
  exact hz _ _ hsum

#print axioms align_odd

end RailBridge.Seam

/-!
# Port rank from the triangle cap

A rank bound on the triangle cap gives the port rank bound for aligned colors.
-/

namespace RailBridge.Seam
open Finset Paired

variable {L E I : Type} [Fintype L] [Fintype E] [Fintype I]

/-- A color change on each sample keeps `ColorRank`. -/
theorem colorRank_flip {L E I : Type} [Fintype L] [Fintype E] [Fintype I]
    {g : E → L × L} {p : I → ℝ} {X : I → E → Bool}
    (hp : ∀ i, 0 ≤ p i) (hr : ColorRank g p X) (f : I → Bool) :
    ColorRank g p (fun i e => X i e ^^ f i) := by
  have hcol : (fun k : I × Bool => color (fun e => X k.1 e ^^ f k.1) k.2) =
      fun k : I × Bool => color (X k.1) (k.2 ^^ f k.1) := by
    funext ⟨i, c⟩
    ext e
    simp only [color, mem_filter, mem_univ, true_and]
    cases X i e <;> cases f i <;> cases c <;> decide
  rw [ColorRank, hcol]
  exact hr.reindex (by norm_num) (fun k : I × Bool => hp k.1)
    (fun k => (k.1, k.2 ^^ f k.1)) fun w => by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      cases h : f i <;> simp [h, Fintype.sum_bool, add_comm]

/-- A color rank bound on the triangle cap gives the port rank bound for aligned colors. -/
theorem align_rank {a : E → L × L} {u : Fin 3 → L} {X : I → E ⊕ Fin 3 → Bool} {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hr : ColorRank (cap a u) p X) (c : Bool) :
    PortRank a u p (fun i => align c (X i)) := by
  have hre : ColorRank (cap a u) p (fun i e =>
      (X i e ^^ X i (.inr (third (X i ∘ Sum.inr)))) ^^ c) :=
    by
      intro α _ h f hS hf
      refine colorRank_flip (g := cap a u)
        (X := fun i e => X i e ^^ X i (.inr (third (X i ∘ Sum.inr)))) hp ?_ (fun _ => c) h f hS hf
      exact colorRank_flip hp hr (fun i => X i (.inr (third (X i ∘ Sum.inr))))
  intro α _ h f hS hf
  refine hre h f (fun k e he => ?_) hf
  rcases e with e | j
  · exact hS k (.inl e) (by simpa [align, color] using he)
  · exact hS k (.inr (j + 1, j + 2)) (Finset.inr_mem_disjSum.mpr (mem_univ _))

#print axioms align_rank

end RailBridge.Seam
