import PentCost

/-!
# Cut price for squares and one pentagon

The cut price is not less than the square shares plus half of the pentagon cost.
-/

namespace SquareAxes

open Finset FractionalCuts Pent

private def pentOrdered (q : Fin 5 × Bool) : Fin 5 × Fin 5 :=
  if q.2 then (q.1 + 1, q.1) else (q.1, q.1 + 1)

private theorem pentOrdered_injective : Function.Injective pentOrdered := by
  exact (show ∀ a b, pentOrdered a = pentOrdered b → a = b by decide)

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {p : Fin 5 → V} {x : V → V → ℝ}

private def pentPair (p : Fin 5 → V) (q : Fin 5 × Bool) : V × V :=
  (p (pentOrdered q).1, p (pentOrdered q).2)

omit [Fintype V] [DecidableEq V] in
private theorem pentPair_inj (hp : Function.Injective p) : Function.Injective (pentPair p) := by
  intro a b hab
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hab
  exact pentOrdered_injective (Prod.ext (hp h₁) (hp h₂))

/-- If a cut crosses only sides of the pentagon, its price is half the number of these sides. -/
theorem OnePentagon.price_on_pentagon (h : OnePentagon v t p x) (f : V → Bool)
    (hf : ∀ a b, 0 < x a b → f a ≠ f b →
      ∃ i, (a = p i ∧ b = p (i+1)) ∨ (a = p (i+1) ∧ b = p i)) :
    price x f = (cost (f ∘ p) : ℝ) / 2 := by
  let w (q : V × V) := fee f q.1 q.2 * x q.1 q.2
  have ho : ∀ q ∉ Set.range (pentPair p), w q = 0 := by
    rintro ⟨a,b⟩ hq
    by_cases he : x a b = 0
    · simp [w,he]
    by_cases ha : f a = f b
    · simp [w,fee,ha]
    rcases hf a b (lt_of_le_of_ne (h.feasible.nonneg a b) (Ne.symm he)) ha with
      ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (hq ⟨(i,false),rfl⟩).elim
    · exact (hq ⟨(i,true),rfl⟩).elim
  have he := Fintype.sum_of_injective (pentPair p) (pentPair_inj h.inj)
    (fun q => w (pentPair p q)) w ho (fun _ => rfl)
  have hw (k : Fin 5) :
      ∑ b : Bool, w (pentPair p (k,b)) = (side ((f ∘ p) k) ((f ∘ p) (k+1)) : ℝ) := by
    simp only [Fintype.sum_bool,w,pentPair,pentOrdered,↓reduceIte,Bool.false_eq_true,
      fee_symm f (p (k+1)) (p k),h.feasible.symm (p (k+1)) (p k),h.pent k]
    by_cases hh : f (p k) = f (p (k+1)) <;> norm_num [fee,side,hh]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type w] at he
  simp_rw [hw] at he
  change 1/2 * (∑ a, ∑ b, w (a,b)) = _
  rw [← he,cost,Nat.cast_sum]
  ring

theorem OnePentagon.squares_cost (h : OnePentagon v t p x) (f : V → Bool) (U : Finset I) :
    (∑ i ∈ U, share (view v f i)) + (cost (f ∘ p) : ℝ) / 2 ≤ price x f := by
  classical
  let c (a b : V) : ℝ := if (∃ k, a = p k) ∧ (∃ k, b = p k) then 0 else fee f a b
  let d (a b : V) : ℝ := if (∃ k, a = p k) ∧ (∃ k, b = p k) then fee f a b else 0
  have hcs (a b : V) : c a b = c b a := by
    simp only [c, and_comm, fee_symm f a b]
  have hcn (a b : V) : 0 ≤ c a b := by
    dsimp only [c]
    split_ifs
    · exact le_rfl
    · exact fee_nonneg f a b
  have hdn (a b : V) : 0 ≤ d a b := by
    dsimp only [d]
    split_ifs
    · exact fee_nonneg f a b
    · exact le_rfl
  have hsq := h.toFrame.squares_le U c hcs hcn
  have hpart (i : I) : part v c i = share (view v f i) := by
    rw [← part_fee]
    refine congrArg ((1 / 2 : ℝ) * ·) (sum_congr rfl fun q _ => ?_)
    have hn : ¬ ∃ k, v (i, q) = p k := fun ⟨k, hk⟩ => h.square_ne (i, q) k hk
    simp [c, hn]
  simp_rw [hpart] at hsq
  let g := pentPair p
  have hgi : Function.Injective g := pentPair_inj h.inj
  let w (q : V × V) : ℝ := d q.1 q.2 * x q.1 q.2
  have hle := sum_le_sum_of_subset_of_nonneg (f := w)
    (subset_univ (univ.image g))
    (fun q _ _ => mul_nonneg (hdn q.1 q.2) (h.feasible.nonneg q.1 q.2))
  rw [sum_image hgi.injOn, Fintype.sum_prod_type w, Fintype.sum_prod_type] at hle
  have hw (k : Fin 5) :
      (∑ b : Bool, w (g (k, b))) = (side ((f ∘ p) k) ((f ∘ p) (k + 1)) : ℝ) := by
    have h1 : (∃ j, p (k + 1) = p j) ∧ (∃ j, p k = p j) := ⟨⟨k + 1, rfl⟩, ⟨k, rfl⟩⟩
    have h2 : (∃ j, p k = p j) ∧ (∃ j, p (k + 1) = p j) := ⟨⟨k, rfl⟩, ⟨k + 1, rfl⟩⟩
    simp only [Fintype.sum_bool, w, g, pentPair, pentOrdered, ↓reduceIte, Bool.false_eq_true, d, h1, h2,
      fee_symm f (p (k + 1)) (p k), h.feasible.symm (p (k + 1)) (p k), h.pent k]
    by_cases hf : f (p k) = f (p (k + 1)) <;> norm_num [fee, side, hf]
  simp_rw [hw] at hle
  have hpent : (cost (f ∘ p) : ℝ) / 2 ≤ objective d x := by
    rw [cost, Nat.cast_sum, objective]
    linarith
  have hsplit : objective c x + objective d x = price x f := by
    have hcd (a b : V) : c a b + d a b = fee f a b := by
      dsimp only [c, d]
      split_ifs <;> ring
    simp only [price, objective, ← mul_add, ← sum_add_distrib, ← add_mul, hcd, fee]
  linarith

theorem OnePentagon.two_cost (h : OnePentagon v t p x) [DecidableEq I] (f : V → Bool)
    {i j : I} (hne : i ≠ j) :
    share (view v f i) + share (view v f j) + (cost (f ∘ p) : ℝ) / 2 ≤ price x f := by
  have hs := h.squares_cost f {i, j}
  rwa [sum_pair hne] at hs

#print axioms OnePentagon.squares_cost
#print axioms OnePentagon.two_cost

theorem Frame.tight_meet_join (h : Frame v x) (f g : V → Bool)
    (hf : price x f = 2) (hg : price x g = 2)
    (hi : PathSubtour.Nonconstant (fun u => f u && g u))
    (hu : PathSubtour.Nonconstant (fun u => f u || g u)) :
    price x (fun u => f u && g u) = 2 ∧ price x (fun u => f u || g u) = 2 := by
  have hfee (a b : V) :
      fee (fun u => f u && g u) a b + fee (fun u => f u || g u) a b ≤
        fee f a b + fee g a b := by
    cases h1 : f a <;> cases h2 : f b <;> cases h3 : g a <;> cases h4 : g b <;>
      norm_num [fee, h1, h2, h3, h4]
  have hsub : price x (fun u => f u && g u) + price x (fun u => f u || g u) ≤
      price x f + price x g := by
    change objective (fee fun u => f u && g u) x + objective (fee fun u => f u || g u) x ≤
      objective (fee f) x + objective (fee g) x
    simp only [objective, ← mul_add, ← sum_add_distrib, ← add_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (hfee a b) (h.feasible.nonneg a b)) (by norm_num)
  constructor <;> linarith [h.price_ge hi, h.price_ge hu]

omit [DecidableEq V] in
theorem pin_complement (i : I) (f : V → Bool) (hf : price x f = 2)
    (hi : shift (view v f i) ≠ 0) (hj : ∀ j, j ≠ i → shift (view v f j) = 0) :
    price x (fun u => !f u) = 2 ∧ shift (view v (fun u => !f u) i) ≠ 0 ∧
      ∀ j, j ≠ i → shift (view v (fun u => !f u) j) = 0 := by
  have hp : price x (fun u => !f u) = price x f := by
    change objective (fee fun u => !f u) x = objective (fee f) x
    have hfee : fee (fun u => !f u) = fee f := by
      funext a b
      cases ha : f a <;> cases hb : f b <;> simp [fee, ha, hb]
    rw [hfee]
  have hs (k : I) : shift (view v (fun u => !f u) k) = shift (view v f k) := by
    have hc (d : Bool) : crosses (view v (fun u => !f u) k) d = crosses (view v f k) d := by
      simp [crosses, view]
    simp [shift, hc]
  exact ⟨hp.trans hf, by rw [hs]; exact hi, fun j hji => by rw [hs]; exact hj j hji⟩

#print axioms Frame.tight_meet_join
#print axioms pin_complement

end SquareAxes
