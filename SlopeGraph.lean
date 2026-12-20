import PairFold

/-!
# Four translations of a finite plane

Each translation gives a matching between two copies of the plane.
Each pair of translations gives a color. The other pair gives its complement.
-/

namespace RailBridge.Slope
open Finset

abbrev Row := Fin 3 × Bool

def ends : Row → Fin 4 × Fin 4
  | (0, false) => (0, 1)
  | (0, true) => (2, 3)
  | (1, false) => (0, 2)
  | (1, true) => (1, 3)
  | (2, false) => (0, 3)
  | (2, true) => (1, 2)

def t (a : Fin 4) : ℕ := ![0, 1, 2, 4] a

abbrev Plane (p : ℕ) := ZMod p × ZMod p
abbrev City (p : ℕ) := Bool × Plane p
abbrev Edge (p : ℕ) := Fin 4 × Plane p

def shift (p : ℕ) (a : Fin 4) : Plane p := (t a, (t a : ZMod p) ^ 2)

def graph (p : ℕ) (e : Edge p) : City p × City p :=
  ((false, e.2), (true, e.2 + shift p e.1))

def color (p : ℕ) [NeZero p] (i : Row) : Finset (Edge p) :=
  {(ends i).1, (ends i).2} ×ˢ univ

def slope (i : Row) : ℕ := t (ends i).1 + t (ends i).2

def label {p : ℕ} (i : Row) (v : City p) : ZMod p :=
  v.2.2 - (slope i : ZMod p) * v.2.1 +
    if v.1 then (t (ends i).1 : ZMod p) * t (ends i).2 else 0

theorem label_edge {p : ℕ} [NeZero p] (i : Row) (e : Edge p) (he : e ∈ color p i) :
    label i (graph p e).1 = label i (graph p e).2 := by
  rcases e with ⟨a, x, y⟩
  simp [color] at he
  rcases he with rfl | rfl <;> simp [label, graph, shift, slope] <;> ring

theorem slope_ne {p : ℕ} (hp : 7 ≤ p) {i j : Row} (hne : i ≠ j) :
    (slope i : ZMod p) ≠ slope j := by
  have h : ∀ k, slope k < 7 := by decide
  intro heq
  have hj := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt ((h i).trans_le hp), ZMod.val_natCast_of_lt ((h j).trans_le hp)] at hj
  exact hne ((show ∀ a b, slope a = slope b → a = b by decide) i j hj)

end RailBridge.Slope

/-!
# Two matchings of each color

Each `color p i` is a union of 2 matchings and gives an `EvenState`.
-/

namespace RailBridge.Slope
open Finset

variable {p : ℕ} [Fact p.Prime]

private theorem sum_shift (p : ℕ) [NeZero p] {M : Type*} [AddCommMonoid M]
    (a : Fin 4) (g : Plane p → M) :
    ∑ x : Plane p, g (x + shift p a) = ∑ x : Plane p, g x :=
  Equiv.sum_comp (Equiv.addRight (shift p a)) g

/-- Each edge is in only one color of each partition. -/
theorem unique_color (p : ℕ) [NeZero p] (i : Fin 3) (e : Edge p) :
    ∃! b : Bool, e ∈ color p (i, b) := by
  refine complementary_unique (color p) (fun j => ?_) i e
  ext ⟨a, x⟩
  simp only [color, mem_compl, mem_product, mem_univ, and_true]
  revert j a
  decide

/-- Each `color p i` is an `EvenState` of `graph p`. -/
theorem color_even (p : ℕ) [NeZero p] (i : Row) :
    EvenState (graph p) (color p i) := by
  intro f
  have hne : (ends i).1 ≠ (ends i).2 := by revert i; decide
  have htwo : ∀ s : ZMod 2, s + s = 0 := by decide
  rw [color, sum_product, sum_pair hne]
  simp only [graph, sum_add_distrib]
  rw [sum_shift p (ends i).1 (fun x => f (true, x)),
      sum_shift p (ends i).2 (fun x => f (true, x))]
  exact htwo _

#print axioms unique_color
#print axioms color_even

end RailBridge.Slope

/-!
# Edge colors of the slope graph

Each index in `Fin 3` selects two of the four translations.
Each vertex has four edges in its star, one for each translation.
Each color map has even parity at each vertex.
Two different edges in the same star get different colors on two of the three indices.
-/

namespace RailBridge.Slope
open Finset

def bit (i : Fin 3) (a : Fin 4) : Bool :=
  decide (a ∈ ({(ends (i,true)).1, (ends (i,true)).2} : Finset (Fin 4)))

def paint (p : ℕ) (i : Fin 3) (e : Edge p) : Bool := bit i e.1

private def sec (p : ℕ) (v : City p) (a : Fin 4) : Edge p :=
  (a, if v.1 then v.2 - shift p a else v.2)

private lemma mem_star_iff (p : ℕ) [NeZero p] (v : City p) (e : Edge p) :
    e ∈ Paired.star (graph p) v ↔ e = sec p v e.1 := by
  rcases v with ⟨side, u⟩
  rcases e with ⟨a, w⟩
  cases side <;> simp [Paired.star, graph, sec, eq_sub_iff_add_eq]

private lemma star_eq_image (p : ℕ) [NeZero p] (v : City p) :
    Paired.star (graph p) v = univ.image (sec p v) := by
  ext e
  rw [mem_star_iff, mem_image]
  constructor
  · intro h
    exact ⟨e.1, mem_univ _, h.symm⟩
  · rintro ⟨a, -, rfl⟩
    rfl

theorem paint_color (p : ℕ) [NeZero p] (i : Row) :
    Paired.color (paint p i.1) i.2 = color p i := by
  have h : ∀ (r : Row) (a : Fin 4), bit r.1 a = r.2 ↔ a = (ends r).1 ∨ a = (ends r).2 := by
    decide
  ext e
  simpa [Paired.color, paint, color] using h i e.1

theorem star_degree (p : ℕ) [NeZero p] (v : City p) : (Paired.star (graph p) v).card = 4 := by
  rw [star_eq_image, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_fin]

theorem paint_parity (p : ℕ) [NeZero p] (i : Fin 3) : Paired.Parity (graph p) (paint p i) := by
  have h : ∀ j : Fin 3, ∑ a : Fin 4, (bit j a).toNat = 2 := by decide
  intro v
  rw [star_eq_image, sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  simp [paint, sec, h i]

theorem paint_sep (p : ℕ) [NeZero p] (v : City p) {e f : Edge p}
    (he : e ∈ Paired.star (graph p) v) (hf : f ∈ Paired.star (graph p) v) (hef : e ≠ f) :
    Paired.sep (fun _ : Fin 3 => 1/3) (paint p) e f = 2/3 := by
  have hne : e.1 ≠ f.1 := fun h => hef <| by
    rw [(mem_star_iff p v e).mp he, (mem_star_iff p v f).mp hf, h]
  have h : ∀ a b : Fin 4, a ≠ b →
      (∑ i : Fin 3, if bit i a = bit i b then (0 : ℕ) else 1) = 2 := by
    decide
  have hcast : ∀ a b : Bool, Paired.diff a b = ((if a = b then (0 : ℕ) else 1 : ℕ) : ℝ) := by
    intro a b
    by_cases hab : a = b <;> simp [Paired.diff, hab]
  simp only [Paired.sep, Paired.rate, paint, hcast, ← mul_sum, ← Nat.cast_sum, h e.1 f.1 hne]
  norm_num

#print axioms paint_color
#print axioms star_degree
#print axioms paint_parity
#print axioms paint_sep

end RailBridge.Slope

/-!
# Components of one color

Each color divides the cities into lines of constant label.
A function that is constant on the edges of one color is constant on each line.
-/

namespace RailBridge.Slope
open Finset

variable {p : ℕ} [Fact p.Prime]

theorem t_ne (hp : 7 ≤ p) {a b : Fin 4} (hne : a ≠ b) :
    (t a : ZMod p) ≠ t b := by
  have h : ∀ c, t c < 7 := by decide
  intro heq
  have hj := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt ((h a).trans_le hp), ZMod.val_natCast_of_lt ((h b).trans_le hp)] at hj
  exact hne ((show ∀ c d, t c = t d → c = d by decide) a b hj)

private def delta (p : ℕ) (i : Row) : ZMod p :=
  (t (ends i).2 : ZMod p) - t (ends i).1

private lemma delta_ne_zero (hp : 7 ≤ p) (i : Row) : delta p i ≠ 0 := by
  exact sub_ne_zero.mpr (t_ne hp ((show ∀ k, (ends k).2 ≠ (ends k).1 by decide) i))

private lemma black_step (i : Row) (f : City p → ℝ)
    (hf : ∀ e ∈ color p i, f (graph p e).1 = f (graph p e).2) (x y : ZMod p) :
    f (false, x, y) = f (false, x + delta p i, y + (slope i : ZMod p) * delta p i) := by
  have h1 := hf ((ends i).2, x, y) (by simp [color])
  have h2 := hf ((ends i).1, x + delta p i, y + (slope i : ZMod p) * delta p i) (by simp [color])
  have hpt : (graph p ((ends i).2, x, y)).2 =
      (graph p ((ends i).1, x + delta p i, y + (slope i : ZMod p) * delta p i)).2 := by
    simp only [graph, shift, slope, delta, Prod.mk_add_mk, Nat.cast_add]
    ext <;> simp <;> ring
  exact h1.trans (hpt ▸ h2.symm)

private lemma black_step_nat (i : Row) (f : City p → ℝ)
    (hf : ∀ e ∈ color p i, f (graph p e).1 = f (graph p e).2)
    (x y : ZMod p) (n : ℕ) :
    f (false, x, y) = f (false, x + n * delta p i, y + (slope i : ZMod p) * (n * delta p i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, black_step i f hf]
    congr 3 <;> push_cast <;> ring

/-- Each function that is constant on the edges of color `i` has one value for each `label i`. -/
theorem component (hp : 7 ≤ p) (i : Row) (f : City p → ℝ)
    (hf : ∀ e ∈ color p i, f (graph p e).1 = f (graph p e).2)
    (v : City p) : f v = f (false, 0, label i v) := by
  have black (x y : ZMod p) : f (false, x, y) = f (false, 0, label i (false, x, y)) := by
    have hmul : (((-x * (delta p i)⁻¹).val : ℕ) : ZMod p) * delta p i = -x := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ (delta_ne_zero hp i), mul_one]
    have h := black_step_nat i f hf x y (-x * (delta p i)⁻¹).val
    rw [hmul] at h
    simpa [label, sub_eq_add_neg] using h
  rcases v with ⟨_ | _, x, y⟩
  · exact black x y
  · set u : Plane p := (x, y) - shift p (ends i).1
    have he : ((ends i).1, u) ∈ color p i := by simp [color]
    have hfe : f (false, u) = f (true, x, y) := by
      simpa [graph, u] using hf ((ends i).1, u) he
    have hle : label i (false, u) = label i (true, x, y) := by
      simpa [graph, u] using label_edge i ((ends i).1, u) he
    rw [← hfe, black u.1 u.2, hle]

#print axioms component

end RailBridge.Slope
