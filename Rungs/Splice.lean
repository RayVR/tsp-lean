import Rungs.Align
import PortJunction

/-!
# Replace two rail pairs by four edges across a cut
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E F H K : Type} [Fintype E] [Fintype F] [Fintype H] [Fintype K]
variable {g : E → V × V} {l : F → W × W}
    {a : Option H → Pin → V} {b : Option K → Pin → W} {π : Pin ≃ Pin}
    {t : H ⊕ K → 𝔽} {u v : 𝔽} {x : E → Bool} {y : F → Bool}
    {s : Option H → Use} {z : Option K → Use}

def splice (g : E → V × V) (a : Option H → Pin → V) (l : F → W × W)
    (b : Option K → Pin → W) (π : Pin ≃ Pin) :=
  TwoPort.junction g (a none) l (b none ∘ π)

def remaining (a : Option H → Pin → V) (b : Option K → Pin → W) :
    H ⊕ K → Pin → V ⊕ W
  | .inl i,p => .inl (a (some i) p)
  | .inr j,p => .inr (b (some j) p)

def includeAt {A : Type} (w : A) (f : H → A) : Option H → A
  | none => w
  | some i => f i

def leftSlot (d : Option (H ⊕ K)) : Option H := d.bind Sum.getLeft?
def rightSlot (d : Option (H ⊕ K)) : Option K := d.bind Sum.getRight?

def useRest (s : Option H → Use) (z : Option K → Use) :=
  Sum.elim (s ∘ some) (z ∘ some)

def splicedRow (x : E → Bool) (y : F → Bool) (u : 𝔽) (s : Option H → Use) :=
  Sum.elim x (Sum.elim y (mark u (s none)))

def samePins (π : Pin ≃ Pin) (u v : 𝔽) (s : Option H → Use) (z : Option K → Use) :=
  ∀ p, mark v (z none) (π p) = mark u (s none) p

omit [Fintype H] [Fintype K] [Fintype E] [Fintype F] in
theorem ends_sum (hs : samePins π u v s z) (a : Option H → Pin → V) (b : Option K → Pin → W)
    (q : V ⊕ W → 𝔽) :
    (∑ p, if mark u (s none) p then
      q (.inl (a none p)) + q (.inr (b none (π p))) else 0) =
      boundarySum (a none) u (s none) (q ∘ Sum.inl) +
      boundarySum (b none) v (z none) (q ∘ Sum.inr) := by
  rw [boundarySum,boundarySum,← Equiv.sum_comp π
    (fun p => if mark v (z none) p then (q ∘ Sum.inr) (b none p) else 0),← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [hs p,Function.comp_apply,ite_add_ite,add_zero]

theorem splice_even (hs : samePins π u v s z)
    (hx : ∀ f, edgeSum g x f +
      ∑ i, boundarySum (a i) (includeAt u (t ∘ Sum.inl) i) (s i) f = 0)
    (hy : ∀ f, edgeSum l y f +
      ∑ i, boundarySum (b i) (includeAt v (t ∘ Sum.inr) i) (z i) f = 0)
    (q : V ⊕ W → 𝔽) :
    edgeSum (splice g a l b π) (splicedRow x y u s) q +
      ∑ i, boundarySum (remaining a b i) (t i) (useRest s z i) q = 0 := by
  have h := congrArg₂ (· + ·) (hx (q ∘ Sum.inl)) (hy (q ∘ Sum.inr))
  simp only [Fintype.sum_option,add_zero] at h
  rw [edgeSum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [splicedRow,Sum.elim_inl,Sum.elim_inr,splice,TwoPort.junction,Function.comp_apply]
  rw [ends_sum hs a b q]
  simp only [includeAt,edgeSum,remaining,useRest,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,boundarySum] at h ⊢
  exact Eq.trans (by ac_rfl) h

#print axioms splice_even

end
end RailBridge.Rungs
