import LinkPairs.Local

/-!
# A balanced orientation with specified links

The inequalities for individual blocks give the full cut inequality
for an extension. Each internal edge occurs in a single block.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {M : Finset E} {p q : E → V} {A : Finset V}

omit [Fintype E] [DecidableEq E] in
theorem endCount_blocks (M : Finset E) (p : E → V) (l : V → I) (A : Finset V) :
    ∑ i, endCount M p (A ∩ block l i) = endCount M p A := by
  simp only [endCount,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : p e ∈ A <;> simp [he]

omit [Fintype I] in
private theorem internal_across (hm : M ⊆ changes g l) (A : Finset V) (i : I) :
    across g (block l i) (A ∩ block l i) =
      inside g (block l i) ∩ (border g A \ M) := by
  ext e
  by_cases he : e ∈ inside g (block l i)
  · obtain ⟨ha,hb⟩ := mem_inside.mp he
    have hh : e ∉ M := fun h =>
      (mem_filter.mp (hm h)).2 ((mem_block.mp ha).trans (mem_block.mp hb).symm)
    simp [across,he,hh,mem_border,ha,hb]
  simp [across,he]

theorem Ends.orient (h : Ends g M p q) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hm : M ⊆ changes g l)
    (hs : ∀ i, Separated g (block l i))
    (he : ∀ i, endCount M p (block l i) = endCount M q (block l i))
    (hd : ∀ i, endCount M p (block l i) ≤ 12) :
    ∃ t : E → V, (∀ e, e ∈ star g (t e)) ∧ (∀ e ∈ M, t e = p e) ∧
      ∀ v, (univ.filter fun e => t e = v).card = 2 := by
  apply h.extend hg hl
  intro A
  have ha := sum_le_sum (s := univ) fun i _ => h.local_balance hg hm (hs i)
    (he i) (hd i) (inter_subset_right (s₁ := A))
  simp_rw [internal_across hm] at ha
  rw [sum_add_distrib,endCount_blocks,endCount_blocks] at ha
  have hu := internal_count g l (border g A \ M) (fun _ : E => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hu
  omega

#print axioms Ends.orient

end
end RailBridge.SixBlock
