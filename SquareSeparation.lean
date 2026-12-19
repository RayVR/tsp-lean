import SquareAxes

/-!
# The edges of a tight cut through two squares

A cut along one axis of a square has weight one on its four edges.
Two such squares use the full weight of a tight cut.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type}

def fee (f : V → Bool) (a b : V) : ℝ := if f a ≠ f b then 1 else 0

theorem fee_symm (f : V → Bool) (a b : V) : fee f a b = fee f b a := by
  simp only [fee, ne_comm (a := f a)]

theorem fee_nonneg (f : V → Bool) (a b : V) : 0 ≤ fee f a b := by
  unfold fee
  split <;> norm_num

def part (v : I × Bool × Bool → V) (c : V → V → ℝ) (i : I) : ℝ :=
  (1 / 2) * ∑ p, c (v (i,p)) (v (i,next p))

def share (c : Bool × Bool → Bool) : ℝ :=
  (1 / 2) * ∑ p, fee c p (next p)

variable {v : I × Bool × Bool → V} {x : V → V → ℝ}

theorem part_fee (f : V → Bool) (i : I) : part v (fee f) i = share (view v f i) := rfl

theorem Along.share_eq {c : Bool × Bool → Bool} {d : Bool} (h : Along c d) :
    share c = 1 := by
  obtain ⟨t, ht⟩ := h
  cases d <;> cases t <;>
    simp only [share, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    norm_num [fee, ht, axis, next]

theorem share_pos {c : Bool × Bool → Bool} {p q : Bool × Bool}
    (h : c p ≠ c q) : 0 < share c := by
  have ha : ∃ a, c a ≠ c (next a) := by
    by_contra! hn
    have he (r) : c r = c (false,false) := by
      rcases r with ⟨_ | _, _ | _⟩
      · rfl
      · exact (hn (false,false)).symm
      · exact hn (true,false)
      · exact (hn (true,true)).trans (hn (true,false))
    exact h ((he p).trans (he q).symm)
  obtain ⟨a,ha⟩ := ha
  unfold share
  apply mul_pos (by norm_num)
  exact sum_pos' (fun _ _ => fee_nonneg _ _ _) ⟨a,mem_univ _,by simp [fee, ha]⟩

variable [Fintype V] [DecidableEq V]

theorem Point.price_ge (h : Point v x) {f : V → Bool} (hf : PathSubtour.Nonconstant f) :
    2 ≤ price x f := by
  let S := univ.filter fun a => f a = true
  have hf' (a : V) : decide (a ∈ S) = f a := by simp [S]
  change 2 ≤ objective (fee f) x
  have he : fee f = CutObjectives.delta S := by
    funext a b
    simp only [fee,CutObjectives.delta,hf']
  rw [he, CutObjectives.objective_delta h.feasible.symm]
  obtain ⟨a,b,hab⟩ := hf
  apply h.feasible.subtour S
  · cases ha : f a <;> cases hb : f b
    · exact (hab (ha.trans hb.symm)).elim
    · exact ⟨b,by simp [S,hb]⟩
    · exact ⟨a,by simp [S,ha]⟩
    · exact (hab (ha.trans hb.symm)).elim
  · intro hS
    apply hab
    rw [← hf' a, ← hf' b, hS]
    simp

def squareOrdered (p : (Bool × Bool) × Bool) :
    (Bool × Bool) × (Bool × Bool) :=
  if p.2 then (next p.1,p.1) else (p.1,next p.1)

private theorem squareOrdered_injective : Function.Injective squareOrdered := by
  exact (show ∀ p q, squareOrdered p = squareOrdered q → p = q by decide)

theorem Point.ordered_injective (h : Point v x) :
    Function.Injective (fun e : I × (Bool × Bool) × Bool =>
      (v (e.1,(squareOrdered e.2).1),v (e.1,(squareOrdered e.2).2))) := by
    intro a b hab
    obtain ⟨h1,h2⟩ := Prod.mk.inj hab
    obtain ⟨hi,hp⟩ := Prod.mk_inj.mp (h.injective h1)
    obtain ⟨_,hq⟩ := Prod.mk_inj.mp (h.injective h2)
    exact Prod.ext hi (squareOrdered_injective (Prod.ext hp hq))

theorem Point.squares_le (h : Point v x) (U : Finset I) (c : V → V → ℝ)
    (hs : ∀ a b, c a b = c b a) (hn : ∀ a b, 0 ≤ c a b) :
    ∑ i ∈ U, part v c i ≤ objective c x := by
  classical
  let g := fun p : I × (Bool × Bool) × Bool =>
    (v (p.1,(squareOrdered p.2).1),v (p.1,(squareOrdered p.2).2))
  have hi : Function.Injective g := h.ordered_injective
  let w := fun p : V × V => c p.1 p.2 * x p.1 p.2
  have hle := sum_le_sum_of_subset_of_nonneg (f := w)
    (subset_univ ((U ×ˢ univ).image g))
    (fun p _ _ => mul_nonneg (hn p.1 p.2) (h.feasible.nonneg p.1 p.2))
  rw [sum_image hi.injOn, sum_product, Fintype.sum_prod_type w] at hle
  have hw (i : I) (p : Bool × Bool) :
      (∑ b : Bool, w (g (i,p,b))) = c (v (i,p)) (v (i,next p)) := by
    simp only [Fintype.sum_bool,w,g,squareOrdered,↓reduceIte,Bool.false_eq_true,
      hs (v (i,next p)) (v (i,p)), h.feasible.symm (v (i,next p)) (v (i,p)),h.half]
    ring
  have hsum (i : I) :
      (∑ p, w (g (i,p))) = ∑ p, c (v (i,p)) (v (i,next p)) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun p _ => hw i p
  simp_rw [hsum] at hle
  simp only [part, ← mul_sum, objective]
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

variable [DecidableEq I]

theorem Point.constant_of_pair {i j : I} {d e : Bool} {f : V → Bool}
    (h : Point v x) (hij : i ≠ j) (hf : price x f = 2)
    (hi : Along (view v f i) d) (hj : Along (view v f j) e)
    {k : I} (hki : k ≠ i) (hkj : k ≠ j) (p q : Bool × Bool) :
    view v f k p = view v f k q := by
  by_contra hn
  have hl := h.squares_le {k,i,j} (fee f) (fee_symm f) (fee_nonneg f)
  simp [hki,hkj,hij,part_fee,hi.share_eq,hj.share_eq] at hl
  change price x f ≥ _ at hl
  linarith [share_pos hn]

#print axioms Point.constant_of_pair

end
end SquareAxes
