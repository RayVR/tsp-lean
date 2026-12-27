import Rungs.Solid

/-!
# Price of the four new edges
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E F H K : Type} [Fintype E] [Fintype F] [Fintype H] [Fintype K]

def quota (n : E → ℕ) (m : F → ℕ) : E ⊕ F ⊕ Pin → ℕ :=
  Sum.elim n (Sum.elim m (fun _ => 4))

def linkCost (u : 𝔽) (c : Pin → ℝ) (s : Use) := bill (mark u s) c

theorem link_sum (u : 𝔽) (c : Pin → ℝ) : ∑ s, linkCost u c s = 2 * ∑ p, c p := by
  unfold linkCost bill mark
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun p _ => fee_twice _ _

def excess (n : E → ℕ) (c : E → ℝ) (r : H → Use → ℝ) (w : Use → ℝ)
    (p : (E → Bool) × (Option H → Use)) :=
  6 * (bill p.1 c + (∑ i, r i (p.2 (some i))) + w (p.2 none)) -
    target n c - 2 * allowanceSum r - 2 * ∑ s, w s

theorem charge {g : E → V × V} {a : Option H → Pin → V} {n : E → ℕ}
    (hg : Flexible g n a) (t : Option H → 𝔽) (d : Option (Option H))
    (c : E → ℝ) (r : H → Use → ℝ) (w q : Use → ℝ) :
    ∃ p : (E → Bool) × (Option H → Use), Realizes g a t d p.1 p.2 ∧
      excess n c r w p + 6 * q (p.2 none) ≤ 2 * ∑ s, q s := by
  obtain ⟨x,s,hx,h⟩ := hg t d c (includeAt (fun i => w i + q i) r)
  refine ⟨(x,s),hx,?_⟩
  simp only [fee,allowanceSum,Fintype.sum_option,includeAt,sum_add_distrib,excess] at h ⊢
  linarith

theorem spliced_price {n : E → ℕ} {m : F → ℕ} {u : 𝔽}
    {x : E → Bool} {s : Option H → Use} {y : F → Bool} {z : Option K → Use}
    (c : E ⊕ F ⊕ Pin → ℝ) (r : H ⊕ K → Use → ℝ)
    (h : excess n (c ∘ Sum.inl) (r ∘ Sum.inl)
          (linkCost u (fun p => c (.inr (.inr p)))) (x,s) +
        excess m (fun e => c (.inr (.inl e))) (r ∘ Sum.inr) (fun _ => 0) (y,z) ≤ 0) :
    6 * (bill (splicedRow x y u s) c + fee (useRest s z) r) ≤
      target (quota n m) c + 2 * allowanceSum r := by
  unfold excess at h
  rw [link_sum] at h
  simp only [target,quota,allowanceSum,fee,bill,linkCost,useRest,splicedRow,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Nat.cast_ofNat,
    ← mul_sum,sum_const_zero] at h ⊢
  linarith

#print axioms spliced_price

end
end RailBridge.Rungs
