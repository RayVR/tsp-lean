import OpenShore
import PathSubtour

/-!
# Lower bounds for a graph with two terminals

The fractional cut bound drops from two to one between the terminals.
The integral lower bounds distinguish a closed walk, an open walk and
two closed components. The last state can occur inside a longer walk.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section

variable {V E : Type} [Fintype E]

def mass (g : E → V × V) (x : E → ℝ) (f : V → Bool) : ℝ :=
  ∑ e, if f (g e).1 ≠ f (g e).2 then x e else 0

/-- The value zero for the denominator permits all real weights. -/
structure Data (d : ℕ) (g : E → V × V) (x w : E → ℝ) (L : ℝ) : Prop where
  distinct : ∀ e, (g e).1 ≠ (g e).2
  pos : ∀ e, 0 ≤ x e
  cost : ∀ e, 0 ≤ w e
  scale : ∀ e, ∃ k : ℕ, (d : ℝ) * x e = k
  parity : ∀ f, ∃ k : ℕ, Even k ∧ (d : ℝ) * mass g x f = k
  value : (∑ e, x e * w e) = L

/-- A nonconstant cut must have an edge with positive multiplicity. -/
def Spans (g : E → V × V) (m : E → ℕ) : Prop :=
  ∀ f, Nonconstant f → 0 < crossing g m f

/-- The support connects after identification of the terminals. -/
def Reaches (g : E → V × V) (m : E → ℕ) (s t : V) : Prop :=
  ∀ f, Nonconstant f → f s = f t → 0 < crossing g m f

/-- A closed walk has bit zero. A walk between the terminals has bit one. -/
def Ends (g : E → V × V) (m : E → ℕ) (s t : V) (p : ℕ) : Prop :=
  ∀ f, crossing g m f % 2 = if f s = f t then 0 else p

structure Segment (d : ℕ) (g : E → V × V) (x w : E → ℝ) (s t : V)
    (L A B D : ℝ) : Prop extends Data d g x w L where
  ne : s ≠ t
  cuts : ∀ f : V → Bool, Nonconstant f →
    (if f s = f t then 2 else 1) ≤ mass g x f
  closed : ∀ m, Spans g m → Ends g m s t 0 → A ≤ price w m
  path : ∀ m, Spans g m → Ends g m s t 1 → B ≤ price w m
  split : ∀ m, Reaches g m s t → Ends g m s t 0 → A - D ≤ price w m

variable {g : E → V × V} {m : E → ℕ} {x w : E → ℝ} {s t : V}
    {L A B D : ℝ} {d : ℕ}

theorem Reaches.spans (h : Reaches g m s t) (he : Ends g m s t 1) :
    Spans g m := by
  intro f hf
  by_cases ht : f s = f t
  · exact h f hf ht
  have hh := he f
  rw [if_neg ht] at hh
  omega

theorem Data.nonneg (h : Data d g x w L) (f : V → Bool) :
    0 ≤ mass g x f :=
  sum_nonneg fun e _ => by split <;> [exact h.pos e; exact le_rfl]

theorem mass_const (g : E → V × V) (x : E → ℝ) (b : Bool) :
    mass g x (fun _ => b) = 0 := by simp [mass]

theorem crossing_const (g : E → V × V) (m : E → ℕ) (b : Bool) :
    crossing g m (fun _ => b) = 0 := by simp [crossing]

theorem Segment.closed_or_path (h : Segment d g x w s t L A B D) {p : ℕ}
    (hp : p ≤ 1) (hs : Reaches g m s t) (he : Ends g m s t p) :
    (if p = 0 then A - D else B) ≤ price w m := by
  split
  · subst p
    exact h.split m hs he
  have : p = 1 := by omega
  subst p
  exact h.path m (hs.spans he) he

end
end TourAmplification
