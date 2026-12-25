import InsertionCuts

/-!
# Exact port quotas from one triangle

A port has odd incidence in a row if its two edge counts have different
parity. Each label of a triangle must attain the odd quota with equality.
This argument applies to walks and to subsets.
-/

namespace RailBridge.Subdivision

open Finset Equiv

namespace LineCore

variable {I : Type} {J : Type} {R : Perm (I × Bool)}

/-- Odd incidence at a port, as a number in {0,1}. -/
def portBit (R : Perm (I × Bool)) (f : I × Bool → ℕ) (p : I × Bool) : ℕ :=
  (f p + f (R.symm p)) % 2

/-- Count rows with odd incidence at the first port. -/
def portTotal [Fintype J] (R : Perm (I × Bool)) (f : J → I × Bool → ℕ) (i : I) : ℕ :=
  ∑ j, portBit R (f j) (i,false)

variable [Fintype I] [DecidableEq I] {M k : ℕ}

omit [Fintype I] in
theorem portTotal_eq [Fintype J] (hR : ∀ p, p.1 ≠ (R p).1)
    (f : J → I × Bool → ℕ) (i : I) :
    portTotal R f i = (univ.filter fun j => Odd (∑ e ∈ side R (i,false), f j e)).card := by
  rw [portTotal,card_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [side_sum_symm hR,Nat.odd_iff,portBit]
  split <;> omega

theorem even_iff_bits (hR : ∀ p, p.1 ≠ (R p).1) (f : I × Bool → ℕ) (i : I) :
    Even (∑ e ∈ incident R i, f e) ↔ portBit R f (i,false) = portBit R f (i,true) := by
  obtain ⟨_,_,hd,hu,_⟩ := split hR i
  rw [← hu,sum_union hd,side_sum_symm hR,side_sum_symm hR,Nat.even_iff]
  unfold portBit
  omega

variable {f : Fin (3*k) → I × Bool → ℕ}

theorem SplitRows.quota (h : SplitRows R M f) (hR : ∀ p, p.1 ≠ (R p).1) (i : I) :
    2*k ≤ portTotal R f i := by
  rw [portTotal_eq hR]
  exact h.2.1 i

theorem SplitRows.bits (h : SplitRows R M f) (hR : ∀ p, p.1 ≠ (R p).1)
    (j : Fin (3*k)) (i : I) :
    portBit R (f j) (i,false) = portBit R (f j) (i,true) :=
  (even_iff_bits hR _ i).mp (h.1 j i)

end LineCore

namespace Insertion

open LineCore

variable {I : Type} [Fintype I] [DecidableEq I] (r : I) {R : Perm (I × Bool)} {k M : ℕ}

theorem triangle_bit (g : (I ⊕ Bool) × Bool → ℕ) (i : Fin 3) :
    portBit (rotation r R) g (ports r (.inr (finRotate 3 i))) =
      (g (ports r (.inr (finRotate 3 i))) + g (ports r (.inr i))) % 2 := by
  rw [portBit,← triangle_step,Equiv.symm_apply_apply]

private theorem triangle_bound (R : Perm (I × Bool)) (g : (I ⊕ Bool) × Bool → ℕ) :
    portBit (rotation r R) g (.inl r,false) +
    portBit (rotation r R) g (.inr false,true) +
    portBit (rotation r R) g (.inr true,true) ≤ 2 := by
  have ha := triangle_bit (R := R) r g 0
  have hb := triangle_bit (R := R) r g 1
  have hc := triangle_bit (R := R) r g 2
  let a := g (ports r (.inr 0))
  let b := g (ports r (.inr 1))
  let c := g (ports r (.inr 2))
  change portBit _ g (.inr false,true) = (b+a)%2 at ha
  change portBit _ g (.inr true,true) = (c+b)%2 at hb
  change portBit _ g (.inl r,false) = (a+c)%2 at hc
  rw [ha,hb,hc]
  omega

/-- All three quotas are tight. The proof uses only even degrees and the quotas. -/
theorem triangle_totals (hR : ∀ p, p.1 ≠ (R p).1)
    {f : Fin (3*k) → (I ⊕ Bool) × Bool → ℕ} (h : SplitRows (rotation r R) M f) :
    portTotal (rotation r R) f (.inl r) = 2*k ∧
    portTotal (rotation r R) f (.inr false) = 2*k ∧
    portTotal (rotation r R) f (.inr true) = 2*k := by
  have hl := loopless r hR
  have hs : portTotal (rotation r R) f (.inl r) + portTotal (rotation r R) f (.inr false) +
      portTotal (rotation r R) f (.inr true) ≤ 6*k := by
    unfold portTotal
    rw [← sum_add_distrib,← sum_add_distrib]
    calc
      _ ≤ ∑ _j : Fin (3*k), 2 := by
        refine sum_le_sum fun j _ => ?_
        rw [h.bits hl j (.inr false),h.bits hl j (.inr true)]
        exact triangle_bound r R (f j)
      _ = _ := by simp; omega
  have ha := h.quota hl (.inl r)
  have hb := h.quota hl (.inr false)
  have hc := h.quota hl (.inr true)
  omega

#print axioms triangle_totals

end Insertion

end RailBridge.Subdivision
