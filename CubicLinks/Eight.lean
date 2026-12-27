import CubicLinks.Price
import CubicLinks.Sharing

/-!
# Three different partitions with one common matching

The factors with the matching use the other three colors.
Only cuts that miss one of these factors need eight exits.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

/-- Each nonconstant cut that misses the matching and one
other color has eight exits or more. -/
def EightExits (g : E → V × V) (k : E → Fin 4) : Prop :=
  ∀ j : Fin 3, ∀ f : V → Bool, PathSubtour.Nonconstant f →
    (∀ e ∈ color (cut k j) true, f (g e).1 = f (g e).2) →
      8 ≤ (changes g f).card

private theorem occurrences (a : Fin 4) :
    (∑ j : Fin 3, if a ≠ 0 ∧ a ≠ j.succ then 1 else 0 : ℕ) +
      2 * (if a = 0 then 1 else 0) = 2 := by
  revert a
  decide

private theorem twice {F : Type} [Fintype F] [DecidableEq F] (c : F → Fin 4) (A : Finset F) :
    (∑ j, (color (cut c j) false ∩ A).card) +
      2 * (edges c 0 ∩ A).card = 2 * A.card := by
  have hf (j) : color (cut c j) false ∩ A = A.filter (fun e => c e ≠ 0 ∧ c e ≠ j.succ) := by
    ext e
    simp only [mem_inter, false_iff,mem_filter,and_comm]
  have he : edges c 0 ∩ A = A.filter (fun e => c e = 0) := by
    ext e
    simp [edges,and_comm]
  simp_rw [hf,he,card_filter]
  rw [sum_comm,mul_sum,← sum_add_distrib]
  simp_rw [occurrences,sum_const,smul_eq_mul,mul_comm A.card 2]

theorem EightExits.price [Nonempty V] (hc : EightExits g k) (hg : Connected g univ)
    (hz : ∀ j, (color (cut k j) false ∩ Z).card ≤ 4) (P : Finset E) :
    2 * (∑ j, repairRank g (color (cut k j) true) P) + (edges k 0 ∩ (P \ Z)).card ≤
      (P \ Z).card := by
  have h (j : Fin 3) : 4 * repairRank g (color (cut k j) true) P ≤
      (color (cut k j) false ∩ (P \ Z)).card := by
    refine price_of_width (D := ∅) hg ?_ (by simpa using hz j) P
    intro f hn hf
    have hs : changes g f ⊆ color (cut k j) false := by
      intro e he
      exact false_iff.mpr (not_or.mp (mt (fun ha => hf e (true_iff.mpr ha)) (mem_filter.mp he).2))
    rw [inter_eq_right.mpr hs]
    exact (hc j f hn hf).trans (Nat.le_add_right _ _)
  have he := sum_le_sum (s := univ) fun j _ => h j
  rw [← mul_sum] at he
  have hw := twice k (P \ Z)
  omega

theorem Shares.budget [Nonempty V] (hs : Shares g k Z) (hg : Connected g univ)
    (hc : EightExits g k) (hz : ∀ j, (color (cut k j) false ∩ Z).card ≤ 4) (P : Finset E) :
    2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) P) ≤ (P \ Z).card := by
  have ht := hc.price hg hz P
  have hh := hs.price hg P
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib]
  omega

theorem Shares.walks [Nonempty V] (hs : Shares g k Z) (hg : Quartic g) (hp : Proper g k)
    (hc : EightExits g k) (hz : ∀ j, (color (cut k j) false ∩ Z).card ≤ 4) :
    TwelveTurns g Z :=
  twelve_turns hg hp (hs.budget (connected_of_four_cuts hg.cuts) hc hz)

#print axioms EightExits.price
#print axioms Shares.walks

end
end RailBridge.CubicLinks
