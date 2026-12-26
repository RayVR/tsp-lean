import TreeMarginals
import TripleTurns
import ShoreCuts

/-!
# One spanning path and a connected reserve

Use one copy of each path edge and two of each other edge.
Partition these copies into two initial rows and a reserve.
The reserve can have mean one half on each edge when the
complement of the path meets the cuts of sizes four and six.
-/

namespace CutParityLaw.Six

open Finset RailBridge
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {L : Finset E} {p : Pattern}

omit [Fintype V] [DecidableEq V] in
private theorem share_sum (g : E → V × V) (a : Fin 4 → V) (L : Finset E)
    (p : Pattern) (b : Bool → ℝ) (z : V → Bool) :
    (∑ e, if z (g e).1 ≠ z (g e).2 then b (decide (e ∈ L)) else 0) +
      (∑ j, if z (a j) then b (parity p j) else 0) =
      b false * outlet g a z + (b true - b false) *
        (crossing g (fun e => (decide (e ∈ L)).toNat) z + pins p (z ∘ a) : ℕ) := by
  simp only [outlet,crossing,pins,Function.comp_apply,Nat.cast_add,Nat.cast_sum,mul_add,
    mul_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [add_add_add_comm,← sum_add_distrib,← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    by_cases h : z (g e).1 = z (g e).2 <;> cases decide (e ∈ L) <;> simp [h]
  refine sum_congr rfl fun j _ => ?_
  cases z (a j) <;> cases parity p j <;> simp

/-- Each smaller cut leaves at least two incidences for the complement.
Count the exterior pins as well as the internal edges. -/
def LeavesTwo (g : E → V × V) (a : Fin 4 → V) (L : Finset E) (p : Pattern) (k : ℕ) : Prop :=
  ∀ z : V → Bool, (∃ v, z v = true) → k ≤ outlet g a z ∨
    crossing g (fun e => (decide (e ∈ L)).toNat) z + pins p (z ∘ a) + 2 ≤ outlet g a z

/-- Row zero is the reserve. The other two rows must connect the graph before repair. -/
def Reserve (g : E → V × V) (L : Finset E) (w : E → ℝ) : Prop :=
  ∃ F : Fin 3 → Finset E, (∀ i, Connected g (F i)) ∧
    (∀ e, (decide (e ∈ L)).toNat + RailBridge.copies F e = 2) ∧
    2 * (∑ e ∈ F 0, w e) ≤ ∑ e, w e

private theorem weighted_reserve {k : ℕ} (hL : Connected g L) (hr : RegularShore g a)
    (hp : p.1 < 3) (hc : LeavesTwo g a L p k) (w : E → ℝ) (b : Fin 3 → Bool → ℝ)
    (hb : ∀ i l, 0 ≤ b i l ∧ b i l ≤ 1)
    (hm : ∀ l : Bool, (∑ i, b i l) = ((2 - l.toNat : ℕ) : ℝ))
    (hs : ∀ i, b i true + b i false = 1)
    (hw : ∀ e l, 2 * (b 0 l * w e) ≤ w e)
    (hcut : ∀ (i) (n t : ℕ), 4 ≤ n → t ≤ n → (k ≤ n ∨ t + 2 ≤ n) →
      2 ≤ b i false * n + (b i true - b i false) * t) :
    Reserve g L w := by
  let x (i : Fin 3) (e : E) := b i (decide (e ∈ L))
  have hall := connected_mono hL (subset_univ L)
  have hn (z : V → Bool) :
      crossing g (fun e => (decide (e ∈ L)).toNat) z + pins p (z ∘ a) ≤ outlet g a z := by
    refine add_le_add (sum_le_sum fun e _ => ?_) (sum_le_sum fun j _ => ?_)
    · split
      · exact (show ∀ b : Bool, b.toNat ≤ 1 by decide) _
      exact le_rfl
    exact (show ∀ b c : Bool, (if b then c.toNat else 0) ≤ b.toNat by decide) _ _
  have hy (i) (P : Finset E) : (repairRank g ∅ P : ℝ) ≤ ∑ e ∈ P, x i e := by
    have ht (u : Bool → ℝ) (hu : u true + u false = 1) :
        ∑ j, u (parity p j) = 2 := by
      have hh : ∀ p : Pattern, p.1 < 3 → ∑ j, (parity p j).toNat = 2 := by
        simp only [Fin.sum_univ_four]
        decide
      have he (l : Bool) : u l = u false + (u true - u false) * l.toNat := by
        cases l <;> simp
      simp_rw [fun j => he (parity p j)]
      rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,hh p hp]
      simp
      linarith
    apply pin_rank hall a _ (fun e => (hb i _).1) _ (ht _ (hs i)) _ P
    intro z hz
    rw [share_sum]
    exact hcut i _ _ (hr.cut z hz) (hn z) (hc z hz)
  obtain ⟨F,hF,he,hw'⟩ := round_packing hall (fun e => 2 - (decide (e ∈ L)).toNat) x
    (fun i e => hb _ _) (fun e => hm _) hy (fun i e => if i = 0 then w e else 0)
  refine ⟨F,hF,fun e => ?_,?_⟩
  · rw [he]
    cases decide (e ∈ L) <;> decide
  simp only [Fin.sum_univ_three,show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
    if_true,if_false,mul_zero,sum_const_zero,add_zero] at hw'
  refine (mul_le_mul_of_nonneg_left hw' (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun e _ => hw _ _

/-- No price restriction is necessary when the goal is three walks. -/
theorem LeavesTwo.unpriced (hc : LeavesTwo g a L p 6) (hL : Connected g L)
    (hr : RegularShore g a) (hp : p.1 < 3) : Reserve g L 0 := by
  refine weighted_reserve hL hr hp hc _ (fun _ l => if l then 1/3 else 2/3)
    (by intro i l; cases l <;> norm_num) (by intro l; cases l <;> norm_num [Fin.sum_univ_three])
    (by intro; norm_num) (by intros; simp) ?_
  intro i n t hn ht h
  have h₁ : (6 : ℝ) + t ≤ 2 * n := by exact_mod_cast (show 6 + t ≤ 2 * n by omega)
  norm_num
  linarith

/-- Give the reserve marginal one half. Each of the other two rows
has marginal one quarter on the path and three quarters elsewhere. -/
theorem LeavesTwo.priced (hc : LeavesTwo g a L p 8) (hL : Connected g L)
    (hr : RegularShore g a) (hp : p.1 < 3) (w : E → ℝ) : Reserve g L w := by
  refine weighted_reserve hL hr hp hc _ (fun i l => if i = 0 then 1/2 else if l then 1/4 else 3/4)
    (by intro i l; dsimp; split_ifs <;> norm_num)
    (by intro l; cases l <;> norm_num [Fin.sum_univ_three,show (2 : Fin 3) ≠ 0 by decide])
    (by intro i; dsimp; split_ifs <;> norm_num) (by intro e l; simp) ?_
  intro i n t hn ht h
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (8 : ℝ) + 2 * t ≤ 3 * n := by exact_mod_cast (show 8 + 2 * t ≤ 3 * n by omega)
  by_cases hi : i = 0 <;> norm_num [hi] <;> linarith

#print axioms LeavesTwo.unpriced
#print axioms LeavesTwo.priced

end
end CutParityLaw.Six
