import Rungs.Rows

/-!
# Three choices at each group of four pins
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E F H K : Type} [Fintype E] [Fintype F] [Fintype H] [Fintype K]

abbrev Pin := Bool × 𝔽
abbrev Use := Option 𝔽

/-- None selects the two rails. A bit selects the rail that starts at that bit. -/
def active : Use → 𝔽 → Bool
  | none,_ => true
  | some i,j => decide (i = j)

def index (t : 𝔽) (p : Pin) := if p.1 then p.2 + t else p.2

def mark (t : 𝔽) (s : Use) (p : Pin) := active s (index t p)

def track (a : Pin → V) (t i : 𝔽) := (a (false,i),a (true,i+t))

def boundarySum (a : Pin → V) (t : 𝔽) (s : Use) (q : V → 𝔽) :=
  ∑ p : Pin, if mark t s p then q (a p) else 0

theorem boundary_tracks (a : Pin → V) (t : 𝔽) (s : Use) (q : V → 𝔽) :
    boundarySum a t s q = ∑ i : 𝔽, if active s i then
      q (track a t i).1 + q (track a t i).2 else 0 := by
  rw [boundarySum,Fintype.sum_prod_type,Fintype.sum_bool]
  have h : (∑ j : 𝔽, if mark t s (true,j) then q (a (true,j)) else 0) =
      ∑ j : 𝔽, if active s j then q (a (true,j+t)) else 0 := by
    rw [← Equiv.sum_comp (Equiv.addRight t)]
    simp [mark,index,add_assoc,twice]
  rw [h,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [mark,index,track,add_comm,ite_add_ite]

theorem active_pair (t : 𝔽) (s : Use) (i : 𝔽) :
    mark t s (false,i) = active s i ∧ mark t s (true,i+t) = active s i := by
  simp [mark,index,add_assoc,twice]

theorem used (t : 𝔽) (s : Use) : ∃ p, mark t s p = true := by
  rcases s with _|j
  · exact ⟨(false,0),rfl⟩
  exact ⟨(false,j),by simp [mark,index,active]⟩

def edgeSum (g : E → V × V) (x : E → Bool) (q : V → 𝔽) :=
  ∑ e, if x e then q (g e).1 + q (g e).2 else 0

def fixedOn (g : E → V × V) (x : E → Bool) (f : V → Bool) : Prop :=
  ∀ e, x e = true → f (g e).1 = f (g e).2

def joined (a : Pin → V) (t : 𝔽) (s : Use) (f : V → Bool) : Prop :=
  ∀ i, active s i = true → f (track a t i).1 = f (track a t i).2

/-- The row uses one or two rails at each opening.
Withhold the rails of at most one opening from the connectivity test. -/
structure Realizes (g : E → V × V) (a : H → Pin → V) (t : H → 𝔽)
    (d : Option H) (x : E → Bool) (s : H → Use) : Prop where
  even : ∀ q, edgeSum g x q + (∑ h, boundarySum (a h) (t h) (s h) q) = 0
  connected : ∀ f, fixedOn g x f →
    (∀ h, some h ≠ d → joined (a h) (t h) (s h) f) → ∀ u v, f u = f v

def bill (x : E → Bool) (c : E → ℝ) := ∑ e, if x e then c e else 0

def target (n : E → ℕ) (c : E → ℝ) := ∑ e, (n e : ℝ) * c e

def fee (s : H → Use) (r : H → Use → ℝ) := ∑ i, r i (s i)

def allowanceSum (r : H → Use → ℝ) := ∑ h, ∑ u, r h u

/-- The edge targets are in sixths. The three choices at any one opening have equal mass.
The twist, opening and prices precede the row. -/
def Flexible (g : E → V × V) (n : E → ℕ) (a : H → Pin → V) : Prop :=
  ∀ (t : H → 𝔽) (d : Option H) (c : E → ℝ) (r : H → Use → ℝ),
    ∃ x s, Realizes g a t d x s ∧
      6 * (bill x c + fee s r) ≤ target n c + 2 * allowanceSum r

#print axioms boundary_tracks

end
end RailBridge.Rungs
