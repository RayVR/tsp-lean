import LinkPairs.Internal

/-!
# The rank test after contraction

For a fixed proper coloring, charge the quotient for the links.
Inside each separated block, six edges of choice can have capacity zero.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

/-- The six rows can pay for all internal label changes without
repairs on the protected edges. -/
def LabelBudget (g : E → V × V) (S : Finset V) (k : E → Fin 4) (Z : Finset E) : Prop :=
  ∀ (Y : Type) [DecidableEq Y] (P : Finset E) (f : Fin 3 × Bool → V → Y),
    (∀ i : Fin 3 × Bool, ∀ e ∈ inside g S, e ∈ color (cut k i.1) i.2 ∨ e ∉ P →
      f i (g e).1 = f i (g e).2) →
    2 * (∑ i, ((S.image (f i)).card - 1)) ≤ (inside g S ∩ (P \ Z)).card

omit [Fintype V] in
theorem Separated.labels (hs : Separated g S) (hg : Quartic g) (hk : Proper g k)
    (hz : (inside g S ∩ Z).card ≤ 6) : LabelBudget g S k Z := by
  intro Y _ P f hf
  have he := proper_internal (P := P) hg hs hk f hf
  have hb := card_sdiff_add_card_inter (inside g S ∩ P) Z
  have ht : ((inside g S ∩ P) ∩ Z).card ≤ 6 := by
    refine le_trans (card_le_card ?_) hz
    exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩
  rw [show inside g S ∩ (P \ Z) = (inside g S ∩ P) \ Z by ext; simp; tauto]
  omega

theorem LabelBudget.rank [Nonempty V] (h : LabelBudget g univ k Z) (hc : Connected g univ)
    (P : Finset E) :
    2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) P) ≤ (P \ Z).card := by
  choose f hf hd using fun i : Fin 3 × Bool => repair_rank_labels hc (color (cut k i.1) i.2) P
  have ha := h V P f (fun i e _ => hf i e)
  simp only [hd,show inside g univ = univ by ext; simp,univ_inter] at ha
  exact ha

theorem proper_lift [Nonempty V] (hg : Quartic g) (hl : Function.Surjective l)
    (hs : ∀ i, Separated g (block l i)) (hk : Proper g k)
    (hz : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6)
    (hq : ∀ Q ⊆ changes g l,
      2 * (∑ i : Fin 3 × Bool, repairRank (Prod.map l l ∘ g) (color (cut k i.1) i.2) Q)
        ≤ (Q \ Z).card) (P : Finset E) :
    2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) P) ≤ (P \ Z).card := by
  have hall := connected_of_four_cuts hg.cuts
  have hc := quotient_connected hl hall
  let X (i : Fin 3 × Bool) := color (cut k i.1) i.2
  choose f hf hd using fun i => repair_rank_labels hall (X i) P
  have hloc (t) : 2 * (∑ i, (((block l t).image (f i)).card - 1)) ≤
      (inside g (block l t) ∩ (P \ Z)).card := by
    exact (hs t).labels hg hk (hz t) V P f (fun i e _ h => hf i e h)
  have hfull (i) : repairRank g (X i) P ≤
      repairRank (Prod.map l l ∘ g) (X i) (P ∩ changes g l) +
        ∑ t, (((block l t).image (f i)).card - 1) := by
    rw [← hd]
    exact contract_price hl hc (X i) P (f i) (fun e h _ => hf i e h)
  have ha := sum_le_sum (s := univ) (fun i _ => hfull i)
  have ht := sum_le_sum (s := univ) (fun t _ => hloc t)
  rw [sum_add_distrib] at ha
  rw [← mul_sum,sum_comm (s := (univ : Finset I))] at ht
  have hh := internal_count g l (P \ Z) (fun _ : E => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  rw [show (P \ Z) ∩ changes g l = (P ∩ changes g l) \ Z by ext; simp; tauto] at hh
  refine (Nat.mul_le_mul_left 2 ha).trans ?_
  rw [mul_add,← hh,add_comm]
  exact Nat.add_le_add ht (hq _ inter_subset_right)

#print axioms proper_lift

end
end RailBridge.SixBlock
