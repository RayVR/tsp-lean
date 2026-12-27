import FactorSwaps.Frequency

/-!
# The weight of a cycle before and after one switch

If two shortest cycles through a vertex share a color, the switch
on the first gives length at least fourteen for the second.
The estimate also holds if an edge has a specified fourth color.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {e : E}

def cycleFee (g : E → V × V) (v : V) (X : Finset E) : ℕ :=
  let n := (cell g X v).card
  if n ≤ 8 then 10 else if 14 ≤ n then 6 else 8

theorem fee_range (g : E → V × V) (v : V) (X : Finset E) :
    6 ≤ cycleFee g v X ∧ cycleFee g v X ≤ 10 := by
  unfold cycleFee
  dsimp only
  split_ifs <;> decide

theorem Girth.fourteen (hg : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (ha : (cell g (firstPair k) v).card ≤ 8)
    (hb : (cell g (nextPair k) v).card ≤ 8) :
    14 ≤ (cell g (nextPair (exchange g v k)) v).card := by
  have := hg.exchange_length hl hp hb fun _ _ =>
    hg.common_eq (first_two hl hp) (next_two hl hp)
      (common hl hp) (cell_closed _ _ _) (cell_closed _ _ _) ha hb
  omega

private theorem switch_fee (hg : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (v : V) :
    2 * cycleFee g v (firstPair k) + cycleFee g v (nextPair k) +
      cycleFee g v (nextPair (exchange g v k)) ≤ 36 := by
  have h := hg.fourteen (v := v) hl hp
  have h' := hg.fourteen (v := v) hl (exchange_proper hl hp v)
  rw [exchange_first,exchange_twice g v k] at h'
  unfold cycleFee
  dsimp only
  split_ifs <;> omega

private theorem fee_sum (hg : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V)
    (P : Coloring g → Prop) [DecidablePred P]
    (hs : ∀ k, P (localSwap v hl k) ↔ P k)
    (hp : ∀ k, P (permute g (Equiv.swap 1 2) k) ↔ P k) :
    ∑ k : Coloring g, (if P k then cycleFee g v (firstPair k.val) else 0) ≤
      ∑ k : Coloring g, if P k then 9 else 0 := by
  let F (k : Coloring g) := if P k then cycleFee g v (firstPair k.val) else 0
  let G (k : Coloring g) := if P k then cycleFee g v (nextPair k.val) else 0
  let R (k : Coloring g) := if P k then 9 else 0
  have h (k : Coloring g) : 2 * F k + G k + G (localSwap v hl k) ≤ 4 * R k := by
    simp only [F,G,R,hs]
    split
    · exact switch_fee hg hl k.property v
    decide
  have he : ∑ k, G k = ∑ k, F k := by
    rw [← Equiv.sum_comp (permute g (Equiv.swap 1 2)) F]
    refine sum_congr rfl fun k _ => ?_
    have he' : nextPair k.val = firstPair (permute g (Equiv.swap 1 2) k).val := by
      ext e
      rw [next_iff,first_iff]
      change k.val e = 0 ∨ k.val e = 2 ↔
        Equiv.swap 1 2 (k.val e) = 0 ∨ Equiv.swap 1 2 (k.val e) = 1
      generalize k.val e = x
      revert x
      decide
    simp only [G,F,hp,he']
  have ht := sum_le_sum (s := univ) fun k _ => h k
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,Equiv.sum_comp (localSwap v hl) G,he] at ht
  change ∑ k, F k ≤ ∑ k, R k
  omega

theorem full_fee (hg : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) :
    ∑ k : Coloring g, cycleFee g v (firstPair k.val) ≤ 9 * Fintype.card (Coloring g) := by
  simpa [mul_comm] using fee_sum hg hl v (fun _ => True) (fun _ => Iff.rfl) (fun _ => Iff.rfl)

private theorem fourth_fee (hg : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) (e : E) :
    ∑ k : Coloring g, (if k.val e = 3 then cycleFee g v (firstPair k.val) else 0) ≤
    ∑ k : Coloring g, if k.val e = 3 then 9 else 0 := by
  apply fee_sum hg hl v (fun k => k.val e = 3)
  · intro k
    change exchange g v k.val e = 3 ↔ k.val e = 3
    unfold exchange
    split
    · generalize k.val e = a
      revert a
      decide
    rfl
  intro k
  change Equiv.swap 1 2 (k.val e) = 3 ↔ k.val e = 3
  generalize k.val e = a
  revert a
  decide

theorem omitted_fee (hg : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) (e : E) :
    ∑ k : Coloring g, (if e ∉ firstPair k.val then cycleFee g v (firstPair k.val) else 0) ≤
    ∑ k : Coloring g, if e ∉ firstPair k.val then 9 else 0 := by
  let π := permute g (Equiv.swap 2 3)
  let F (k : Coloring g) := if k.val e = 3 then cycleFee g v (firstPair k.val) else 0
  let R (k : Coloring g) := if k.val e = 3 then 9 else 0
  have h (k : Coloring g) (a : ℕ) :
      (if e ∉ firstPair k.val then a else 0) =
      (if k.val e = 3 then a else 0) + if (π k).val e = 3 then a else 0 := by
    have he : (π k).val e = 3 ↔ k.val e = 2 := by
      change Equiv.swap 2 3 (k.val e) = 3 ↔ k.val e = 2
      generalize k.val e = x
      revert x
      decide
    simp only [first_iff,he]
    split_ifs <;> omega
  have he (k : Coloring g) : firstPair (π k).val = firstPair k.val := by
    ext j
    rw [first_iff,first_iff]
    change Equiv.swap 2 3 (k.val j) = 0 ∨ Equiv.swap 2 3 (k.val j) = 1 ↔ _
    generalize k.val j = x
    revert x
    decide
  have hh (k : Coloring g) :
      (if e ∉ firstPair k.val then cycleFee g v (firstPair k.val) else 0) =
      F k + F (π k) := by simp only [F,h,he]
  simp_rw [hh,show ∀ k : Coloring g, (if e ∉ firstPair k.val then 9 else 0) =
    R k + R (π k) from fun k => h k 9]
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp π F,Equiv.sum_comp π R]
  exact add_le_add (fourth_fee hg hl v e) (fourth_fee hg hl v e)

#print axioms Girth.fourteen
#print axioms omitted_fee

end
end RailBridge.FactorSwap
