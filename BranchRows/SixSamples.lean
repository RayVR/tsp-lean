import BranchRows.SixGraph
import BranchRows.Layouts
import BranchRows.Laws
import BranchRows.Response

/-!
# Block colors from the even sets of a six-regular graph
-/

namespace RailBridge.Branch.Generic
open Finset Paired Uniform
open scoped Classical
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {a : B × Hub ≃ E × Bool}

/-- One base coloring and a common copy index determine one row per block. -/
abbrev Sample (a : B × Hub ≃ E × Bool) := EvenColors (baseSix a) × Fin 3

def choiceAt {a : B × Hub ≃ E × Bool} (i : Sample a) (b : B) : FourBits × Fin 3 :=
  (nibble (fun v => i.1.val (a (b,v)).1), i.2)

def flipAt {a : B × Hub ≃ E × Bool} (i : Sample a) (b : B) : Bool :=
  i.1.val (a (b,false,0)).1

def paint (R : B → TableInk (FourBits × Fin 3)) (i : Sample a) :
    (B × Cell) ⊕ E → Bool
  | .inl (b,j) => (R b).bit (choiceAt i b) j ^^ flipAt i b
  | .inr e => i.1.val e

omit [Fintype B] [DecidableEq E] in
theorem lead_color (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (i : Sample a) (b : B) (v : Hub) :
    i.1.val (a (b,v)).1 = (sixLayout.stub (choiceAt i b) v ^^ flipAt i b) := by
  let f := fun v : Hub => i.1.val (a (b,v)).1
  have he : Even (∑ v, (f v).toNat) := by
    have h := i.1.property b
    rw [← baseSix_star hd, sum_image (hd b).injOn] at h
    exact h
  have h := congrFun (normalized_eq_completed f he) v
  change f v = (completedNibble (nibble f) v ^^ f (false,0))
  rw [← h]
  simp

omit [Fintype B] [DecidableEq E] in
theorem paint_star (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (R : B → TableInk (FourBits × Fin 3)) (i : Sample a) (b : B) (v : Hub) :
    paint R i ∘ portsSix a b v =
      fun j => (R b).starBits sixLayout (choiceAt i b) v j ^^ flipAt i b := by
  funext j
  cases j using Fin.cases
  · exact lead_color hd i b v
  · rfl

variable {R : B → TableInk (FourBits × Fin 3)} {r : B} {s : Fin 4}
    {p : B → Hub → Fin 4 → ℝ}

theorem paint_parity (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (h : ∀ b, BlockLaw sixLayout (R b) (if b = r then some (false, 0) else none) s (p b))
    (i : Sample a) : Parity (graphSix a) (paint R i) := by
  rintro ⟨b,v⟩
  rw [← portsSix_star hd,sum_image (portsSix_injective a b v).injOn]
  change Even (∑ j, ((paint R i ∘ portsSix a b v) j).toNat)
  rw [paint_star hd]
  exact even_switch_four _ _ ((h b).even _ v)

theorem sum_choices (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (b : B) (f : FourBits × Fin 3 → ℝ) :
    (∑ i : Sample a, f (choiceAt i b)) =
      (Fintype.card (Sample a) : ℝ) * (∑ m, f m) / 48 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin]
  have h := mean_nibble hc b _ (hd b) (baseSix_star hd b)
    (fun m => ∑ j, f (m,j))
  simp only [choiceAt,Function.comp_def] at *
  push_cast
  linarith

theorem mean_state_six (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (R : B → TableInk (FourBits × Fin 3)) (b : B) (v : Hub) (q : Fin 4 → ℝ) :
    (∑ i : Sample a, q (cutState (paint R i ∘ portsSix a b v))) =
      (Fintype.card (Sample a) : ℝ) *
        (∑ m, q (cutState ((R b).starBits sixLayout m v))) / 48 := by
  simp_rw [paint_star hd,cutState_flip]
  exact sum_choices hd hc b (fun m => q (cutState ((R b).starBits sixLayout m v)))

#print axioms paint_parity
#print axioms mean_state_six

end
end RailBridge.Branch.Generic
