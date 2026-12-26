import GridDistance

/-!
# Cost of a cyclic lift in the maximum coordinate metric

The sum of the projection prices is smaller than the grid price.
The lift moves only one unit of base weight per copy.
The extra cost per copy is at most seven times the base diameter bound.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

open CutObjectives

variable {V : Type} {k n B : ℕ} {f : V → V → ℕ}
    {σ : Equiv.Perm (Fin k → Fin n)} {label : Fin k → V}


theorem projected_le_box (hl : Function.Surjective label)
    (hd : ∀ i, f i i = 0) (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j l, f i l ≤ f i j + f j l) (hb : ∀ i j, f i j ≤ B)
    (r : V) (p q : (Fin k → Fin n) × V) :
    price r (fun i j => (f i j : ℝ)) p q ≤ (boxDist (site B label f) p q : ℝ) ∧
    price r (fun i j => (f i j : ℝ)) p q ≤ 2*(B : ℝ) := by
  obtain ⟨i,v⟩ := p
  obtain ⟨j,w⟩ := q
  rw [price_eq (fun i => by simp [hd])]
  simp only
  split
  · subst j
    rw [site_same B hl hd hs ht]
    refine ⟨le_rfl,?_⟩
    exact_mod_cast (by have := hb v w; omega : f v w ≤ 2*B)
  rename_i h
  have h₁ : (f v r : ℝ) + f r w ≤ 2*B := by
    exact_mod_cast (by have := hb v r; have := hb r w; omega : f v r + f r w ≤ 2*B)
  exact ⟨h₁.trans (by exact_mod_cast site_different label hb h v w),h₁⟩

variable [DecidableEq V] {S : Finset V} {r : V} {x : V → V → ℝ}

private theorem pin_step (hb : ∀ i j, f i j ≤ B)
    (hσ : ∀ i j, Nat.dist (i j).val (σ i j).val ≤ 2) (i) (a b : V) :
    boxDist (site B label f) (pin σ r S i a b) (pin σ r S i b a) ≤ 7*B := by
  apply site_step label hb
  intro j
  unfold shift
  split_ifs <;> simp only [Equiv.refl_apply,Nat.dist_self] <;>
    first | omega | exact hσ i j | rw [Nat.dist_comm]; exact hσ i j

/-- A bound on each support edge, independent of the number of copies. -/
theorem support_step (hb : ∀ i j, f i j ≤ B)
    (hσ : ∀ i j, Nat.dist (i j).val (σ i j).val ≤ 2)
    (p q : (Fin k → Fin n) × V) (h : 0 < point σ r S x p q) :
    boxDist (site B label f) p q ≤ 7*B := by
  obtain ⟨i,v⟩ := p
  obtain ⟨j,w⟩ := q
  unfold point at h
  simp only at h
  split at h
  · rename_i he
    have hs := pin_step (label := label) (r := r) (S := S) hb hσ ((shift σ r S v w).symm i) v w
    unfold pin at hs
    rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply] at hs
    exact hs
  exact (lt_irrefl 0 h).elim

variable [Fintype V]

private theorem move_cost (hx : SubtourFeasible x) (hS : ∑ v ∈ S, x r v = 1) (B : ℕ) :
    objective (fun i j => if i = r ∧ j ∈ S then 7*(B : ℝ) else 0) x +
    objective (fun i j => if j = r ∧ i ∈ S then 7*(B : ℝ) else 0) x = 7*B := by
  let w (i j : V) : ℝ := if i = r ∧ j ∈ S then 7*(B : ℝ) else 0
  have he : objective (fun i j => w j i) x = objective w x := by
    unfold objective
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hx.symm j i]
  have hw : objective w x = (1/2 : ℝ) * (7*B) := by
    unfold objective
    rw [sum_eq_single_of_mem r (mem_univ r)]
    · simp only [w,true_and,ite_mul,zero_mul,← sum_filter]
      simp [← mul_sum,hS]
    intro i _ hi
    simp [w,hi]
  change objective w x + objective (fun i j => w j i) x = 7*B
  rw [he,hw]
  ring

theorem lift_cost (hl : Function.Surjective label) (hx : SubtourFeasible x) (hS : ∑ v ∈ S, x r v = 1)
    (hd : ∀ i, f i i = 0) (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j l, f i l ≤ f i j + f j l) (hb : ∀ i j, f i j ≤ B)
    (hσ : ∀ i j, Nat.dist (i j).val (σ i j).val ≤ 2) :
    objective (fun p q => (boxDist (site B label f) p q : ℝ)) (point σ r S x) ≤
      (Fintype.card (Fin k → Fin n) : ℝ) *
        (objective (fun i j => (f i j : ℝ)) x + 7*B) := by
  rw [point_value,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [← move_cost hx hS B,← objective_add,← objective_add]
  apply HalfCuts.objective_mono hx
  intro a b
  have hv : (boxDist (site B label f) (pin σ r S i a b) (pin σ r S i b a) : ℝ) ≤
      7*B := by exact_mod_cast pin_step (label := label) hb hσ i a b
  by_cases ha : a = r ∧ b ∈ S
  · rw [if_pos ha]
    split <;> linarith [Nat.cast_nonneg (α := ℝ) (f a b)]
  by_cases h : b = r ∧ a ∈ S
  · rw [if_pos h,if_neg ha]
    linarith [Nat.cast_nonneg (α := ℝ) (f a b)]
  simp [pin,shift,ha,h,site_same B hl hd hs ht]

#print axioms support_step
#print axioms lift_cost

end
end RailBridge.Layers
