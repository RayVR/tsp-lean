import LabelRank
import PairBase

/-!
# Three binary flows

Each bit divides the edge set into two even subgraphs.
For a label `f`, the edge differences in one color must also come from vertex labels.
-/

namespace RailBridge.Binary
open Finset
variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2} {s : Fin 3 → E → ZMod 2}

def diff (g : E → V × V) (f : V → ZMod 2) (e : E) := f (g e).1 - f (g e).2

def Flow [Fintype E] (g : E → V × V) (x : E → ZMod 2) : Prop :=
  ∀ f, ∑ e, x e * diff g f e = 0

def Independent (g : E → V × V) (s : Fin 3 → E → ZMod 2) : Prop :=
  ∀ f d : Fin 3 → V → ZMod 2,
    (∀ i e, diff g (d i) e = s i e * diff g (f i) e) →
    (∀ v u, ∑ i, f i v = ∑ i, f i u) → ∀ i v u, f i v = f i u

def triple (x y : E → ZMod 2) : Fin 3 → E → ZMod 2 :=
  ![x, y, fun e => x e + y e]

def Pencil (g : E → V × V) (x y : E → ZMod 2) : Prop :=
  ∀ f h r t : V → ZMod 2,
    (∀ e, diff g r e = x e * diff g f e + y e * diff g h e) →
    (∀ e, diff g t e = x e * diff g h e + y e * diff g f e + y e * diff g h e) →
    (∀ v u, f v = f u) ∧ (∀ v u, h v = h u)

end RailBridge.Binary

/-!
# Rank limit from `Independent` binary flows

On a connected graph, `Independent` flows give `Separates` in `ZMod 2` for one row of ones.
Then `Separates.bound` gives `ColorRank` with equal weight `1 / 3` on each flow.
-/

namespace RailBridge.Binary
open Finset
variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2} {s : Fin 3 → E → ZMod 2}

open Paired

private lemma separates_of_independent [Fintype E]
    (hh : Connected g univ) (hs : Independent g s) :
    Separates g (fun i : Fin 3 × Bool => color (fun e => decide (s i.1 e = 1)) i.2)
      (fun (_ : Unit) (_ : Fin 3 × Bool) => (1 : ZMod 2)) := by
  intro L hL hsum
  let f : Fin 3 → V → ZMod 2 := fun i v => L (i, true) v + L (i, false) v
  let d : Fin 3 → V → ZMod 2 := fun i v => L (i, false) v
  have hdiff : ∀ i e, diff g (d i) e = s i e * diff g (f i) e := by
    intro i e
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (s i e) with h0 | h1
    · have he : e ∈ color (fun e => decide (s i e = 1)) false := by
        simp [color, h0]
      have hconst := hL (i, false) e he
      simp [diff, d, h0, hconst]
    · have he : e ∈ color (fun e => decide (s i e = 1)) true := by
        simp [color, h1]
      have hconst := hL (i, true) e he
      simp [diff, d, f, h1, hconst]
  have hfsum : ∀ v u, ∑ i, f i v = ∑ i, f i u := by
    intro v u
    have h := hsum () v u
    simpa [f, Fintype.sum_prod_type, Fintype.sum_bool] using h
  have hf : ∀ i v u, f i v = f i u := hs f d hdiff hfsum
  have hd : ∀ i u v, d i u = d i v := by
    intro i u v
    have hconn := hh (fun w => decide (d i w = d i u)) (fun e _ => by
      have hdf : diff g (f i) e = 0 := sub_eq_zero.mpr (hf i (g e).1 (g e).2)
      have hde : d i (g e).1 = d i (g e).2 := sub_eq_zero.mp (by
        change diff g (d i) e = 0
        rw [hdiff i e, hdf, mul_zero])
      simp [hde]) u v
    exact (by simpa using hconn : d i v = d i u).symm
  rintro ⟨i, b⟩ u v
  cases b
  · exact hd i u v
  · have h1 := hf i u v
    change L (i, true) u + d i u = L (i, true) v + d i v at h1
    rw [hd i u v] at h1
    exact add_right_cancel h1

/-- Give `ColorRank` with equal weight `1 / 3` from `Connected` and `Independent`. -/
theorem Independent.rank [Fintype V] [Nonempty V] [DecidableEq V] [Fintype E]
    (hh : Connected g univ) (hs : Independent g s) :
    ColorRank g (fun _ : Fin 3 => 1/3) (fun i e => decide (s i e = 1)) := by
  exact (separates_of_independent hh hs).bound (fun _ => (1 : ℝ) / 3) (w := 1 / 3)
    (by norm_num) (fun _ => le_rfl) (by simp)

#print axioms Independent.rank

end RailBridge.Binary

/-!
# Binary flow colors

The sum of two binary flows is a binary flow.
Each binary flow divides the edge set into two even subgraphs.
-/

namespace RailBridge.Binary
open Finset
variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2} {s : Fin 3 → E → ZMod 2}

open Paired

variable [Fintype E]

theorem Flow.add (hx : Flow g x) (hy : Flow g y) : Flow g (fun e => x e + y e) := by
  intro f
  simp only [add_mul, sum_add_distrib, hx f, hy f, add_zero]

private lemma ind_bit (a : ZMod 2) (b : Bool) :
    (if decide (a = 1) = b then (1 : ZMod 2) else 0) = if b then a else 1 + a := by
  fin_cases a <;> cases b <;> rfl

theorem Flow.even (h : Flow g x) (hG : EvenState g univ) (b : Bool) :
    EvenState g (color (fun e => decide (x e = 1)) b) := by
  have h1 : Flow g (fun _ => 1) := by
    intro f
    simpa [diff, CharTwo.sub_eq_add] using hG f
  have h0 : Flow g (fun e => 1 + x e) := h1.add h
  intro f
  rw [color, sum_filter]
  have hsum : (∑ e, if decide (x e = 1) = b then f (g e).1 + f (g e).2 else 0) =
      ∑ e, (if b then x e else 1 + x e) * diff g f e := by
    refine sum_congr rfl fun e _ => ?_
    rw [← ind_bit (x e) b, diff, CharTwo.sub_eq_add]
    split_ifs <;> simp
  rw [hsum]
  cases b
  · exact h0 f
  · exact h f

#print axioms Flow.add
#print axioms Flow.even

end RailBridge.Binary

/-!
# Independence from the pencil condition

The `Pencil` condition gives `Independent` for `triple x y`.
-/

namespace RailBridge.Binary
open Finset
variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2} {s : Fin 3 → E → ZMod 2}

private lemma diff_add (p q : V → ZMod 2) (e : E) :
    diff g (p + q) e = diff g p e + diff g q e := by
  simp only [diff, Pi.add_apply]
  ring

theorem Pencil.independent (hp : Pencil g x y) : Independent g (triple x y) := by
  intro f d hd hsum
  have hsum' : ∀ v u, f 0 v + f 1 v + f 2 v = f 0 u + f 1 u + f 2 u := by
    intro v u
    simpa [Fin.sum_univ_three] using hsum v u
  have hf2 : ∀ e, diff g (f 2) e = diff g (f 0) e + diff g (f 1) e := by
    intro e
    have h0 := hsum' (g e).1 (g e).2
    have h1 : diff g (f 0) e + diff g (f 1) e + diff g (f 2) e = 0 := by
      simp only [diff, CharTwo.sub_eq_add]
      calc
        f 0 (g e).1 + f 0 (g e).2 + (f 1 (g e).1 + f 1 (g e).2) +
            (f 2 (g e).1 + f 2 (g e).2)
            = (f 0 (g e).1 + f 1 (g e).1 + f 2 (g e).1) +
              (f 0 (g e).2 + f 1 (g e).2 + f 2 (g e).2) := by ring
        _ = (f 0 (g e).2 + f 1 (g e).2 + f 2 (g e).2) +
              (f 0 (g e).2 + f 1 (g e).2 + f 2 (g e).2) := by rw [h0]
        _ = 0 := CharTwo.add_self_eq_zero _
    rw [← zero_add (diff g (f 2) e),
      ← CharTwo.add_self_eq_zero (diff g (f 0) e + diff g (f 1) e),
      add_assoc, h1, add_zero]
  have hr : ∀ e, diff g (d 0 + d 1) e = x e * diff g (f 0) e + y e * diff g (f 1) e := by
    intro e
    rw [diff_add, hd 0 e, hd 1 e]
    rfl
  have ht : ∀ e, diff g (d 0 + d 2) e =
      x e * diff g (f 1) e + y e * diff g (f 0) e + y e * diff g (f 1) e := by
    intro e
    rw [diff_add, hd 0 e, hd 2 e, hf2 e]
    change x e * diff g (f 0) e + (x e + y e) * (diff g (f 0) e + diff g (f 1) e) = _
    calc
      x e * diff g (f 0) e + (x e + y e) * (diff g (f 0) e + diff g (f 1) e)
          = (x e * diff g (f 0) e + x e * diff g (f 0) e) +
            (x e * diff g (f 1) e + y e * diff g (f 0) e + y e * diff g (f 1) e) := by ring
      _ = x e * diff g (f 1) e + y e * diff g (f 0) e + y e * diff g (f 1) e := by
        rw [CharTwo.add_self_eq_zero, zero_add]
  obtain ⟨hf0, hf1⟩ := hp (f 0) (f 1) (d 0 + d 1) (d 0 + d 2) hr ht
  intro i v u
  fin_cases i
  · exact hf0 v u
  · exact hf1 v u
  · have hvu := hsum' v u
    rw [hf0 v u, hf1 v u] at hvu
    exact add_left_cancel hvu

#print axioms Pencil.independent

end RailBridge.Binary

namespace RailBridge.Binary
open Finset
variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2} {s : Fin 3 → E → ZMod 2}

open TSPRealTours FractionalCuts

variable [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype E]

/-- Three independent flows give one distribution of tours for all symmetric metrics.
Each of the six even subgraphs can have more than one component. -/
theorem Independent.tours (h : Independent g s)
    (hg : Connected g univ) (he : EvenState g univ)
    (hs : ∀ i, Flow g (s i)) (o : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c o (l i) o) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        objective c (graphPoint 4 g) := by
  classical
  exact Paired.ColorRank.tours (p := fun _ : Fin 3 => 1/3)
    (x := fun i e => decide (s i e = 1)) (h.rank hg) (fun _ => by norm_num) (by norm_num)
      (fun i b => (hs i).even he b) o

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
theorem triple_flow (hx : Flow g x) (hy : Flow g y) : ∀ i, Flow g (triple x y i) := by
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hx.add hy

#print axioms Independent.tours

end RailBridge.Binary

namespace RailBridge.Binary
open Finset
variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2} {s : Fin 3 → E → ZMod 2}

/-- Each color carries two bits. -/
abbrev Tint := ZMod 2 × ZMod 2

/-- Multiplication in the basis with the relation t² = t + 1. -/
def scale (a u : Tint) : Tint :=
  (a.1 * u.1 + a.2 * u.2, a.1 * u.2 + a.2 * u.1 + a.2 * u.2)

def Aligned (g : E → V × V) (p : E → Tint) (f h : V → Tint) : Prop :=
  ∀ e, h (g e).1 - h (g e).2 = scale (p e) (f (g e).1 - f (g e).2)

def Rigid (g : E → V × V) (p : E → Tint) : Prop :=
  ∀ f h, Aligned g p f h → ∀ u v, f u = f v ∧ h u = h v

end RailBridge.Binary

/-!
# Rigid edge labels

A `Rigid` map gives a `Pencil` from its two bit parts.
It also gives `Connected g univ`.
-/

namespace RailBridge.Binary
open Finset
variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2} {s : Fin 3 → E → ZMod 2}
    {p : E → Tint}

/-- A `Rigid` map gives a `Pencil` from its two bit parts. -/
theorem Rigid.pencil (hr : Rigid g p) :
    Pencil g (fun e => (p e).1) (fun e => (p e).2) := by
  intro f h r t h1 h2
  have hal : Aligned g p (fun v => (f v, h v)) (fun v => (r v, t v)) := fun e =>
    Prod.ext (h1 e) (h2 e)
  have hconst := hr (fun v => (f v, h v)) (fun v => (r v, t v)) hal
  exact ⟨fun v u => congrArg Prod.fst (hconst v u).1,
    fun v u => congrArg Prod.snd (hconst v u).1⟩

/-- A `Rigid` map gives `Connected g univ`. -/
theorem Rigid.connected [Fintype E] (hr : Rigid g p) : Connected g univ := by
  intro b hb u v
  have hal : Aligned g p (fun _ => (0, 0)) (fun w => (if b w then 1 else 0, 0)) := by
    intro e
    have he : b (g e).1 = b (g e).2 := hb e (mem_univ e)
    ext <;> simp [scale, he]
  have hEq := congrArg Prod.fst (hr _ _ hal u v).2
  cases hu : b u <;> cases hv : b v <;> simp_all

#print axioms Rigid.pencil
#print axioms Rigid.connected

end RailBridge.Binary
