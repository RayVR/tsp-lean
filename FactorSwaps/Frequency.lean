import FactorSwaps.Exchange

/-!
# Frequency of a shortest cycle at a prescribed vertex

Count all proper colorings. A global permutation identifies the counts
for two color pairs. The local involution prevents three short cycles
in the same test.
-/

namespace RailBridge.FactorSwap
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {n : ℕ} {X Y : Finset E} {A B : Finset V} {v : V}

open scoped Classical

abbrev Coloring (g : E → V × V) := {k : E → Fin 4 // Proper g k}

def short (g : E → V × V) (n : ℕ) (v : V) (X : Finset E) : ℝ :=
  if (cell g X v).card ≤ n then 1 else 0

omit [Fintype V] in
def permute (g : E → V × V) (π : Equiv.Perm (Fin 4)) :
    Equiv.Perm (Coloring g) where
  toFun k := ⟨π ∘ k.val,proper_permute k.property π⟩
  invFun k := ⟨π.symm ∘ k.val,proper_permute k.property π.symm⟩
  left_inv _ := Subtype.ext (funext fun _ => π.symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun _ => π.apply_symm_apply _)

private def localSwap (v : V) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    Equiv.Perm (Coloring g) where
  toFun k := ⟨exchange g v k.val,exchange_proper hl k.property v⟩
  invFun k := ⟨exchange g v k.val,exchange_proper hl k.property v⟩
  left_inv _ := Subtype.ext (exchange_twice g v _)
  right_inv _ := Subtype.ext (exchange_twice g v _)

private theorem next_sum (g : E → V × V) (n : ℕ) (v : V) :
    ∑ k : Coloring g, short g n v (nextPair k.val) =
      ∑ k : Coloring g, short g n v (firstPair k.val) := by
  rw [← Equiv.sum_comp (permute g (Equiv.swap 1 2))
    (fun k => short g n v (firstPair k.val))]
  refine sum_congr rfl fun k _ => congrArg (short g n v) ?_
  ext e
  rw [next_iff,first_iff]
  change k.val e = 0 ∨ k.val e = 2 ↔
    Equiv.swap 1 2 (k.val e) = 0 ∨ Equiv.swap 1 2 (k.val e) = 1
  generalize k.val e = x
  revert x
  decide

theorem other_sum (g : E → V × V) (n : ℕ) (v : V) :
    ∑ k : Coloring g, short g n v (univ \ firstPair k.val) =
      ∑ k : Coloring g, short g n v (firstPair k.val) := by
  let π : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  rw [← Equiv.sum_comp (permute g π) (fun k => short g n v (firstPair k.val))]
  refine sum_congr rfl fun k _ => congrArg (short g n v) ?_
  ext e
  simp only [mem_sdiff,mem_univ,true_and,first_iff]
  change ¬(k.val e = 0 ∨ k.val e = 1) ↔ π (k.val e) = 0 ∨ π (k.val e) = 1
  generalize k.val e = x
  unfold π
  revert x
  decide

private theorem triple {m a b c : ℕ} (h : a ≤ m → b ≤ n → n < c) :
    (if a ≤ m then 1 else 0 : ℝ) + (if b ≤ n then 1 else 0) +
      (if c ≤ n then 1 else 0) ≤ 2 := by
  split_ifs <;> norm_num
  omega

/-- The cycle for the switch and the cycle it breaks can have different length limits. -/
theorem switch_count {m : ℕ} (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V)
    (hbreak : ∀ k : Coloring g, (cell g (firstPair k.val) v).card ≤ m →
      (cell g (nextPair k.val) v).card ≤ n →
      n < (cell g (nextPair (exchange g v k.val)) v).card) :
    (∑ k : Coloring g, short g m v (firstPair k.val)) +
      2 * ∑ k : Coloring g, short g n v (firstPair k.val) ≤ 2 * Fintype.card (Coloring g) := by
  let s := localSwap v hl
  let a := fun k : Coloring g => short g m v (firstPair k.val)
  let b := fun k : Coloring g => short g n v (nextPair k.val)
  have h (k : Coloring g) : a k + b k + b (s k) ≤ 2 := by
    change short _ _ _ _ + short _ _ _ _ + short g n v (nextPair (exchange g v k.val)) ≤ 2
    exact triple (hbreak k)
  have hs : (∑ k, (a k + b k + b (s k))) ≤ ∑ _k : Coloring g, (2:ℝ) :=
    sum_le_sum fun k _ => h k
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp s b] at hs
  have he : ∑ k, b k = ∑ k : Coloring g, short g n v (firstPair k.val) := next_sum g n v
  rw [he,sum_const,nsmul_eq_mul,card_univ] at hs
  dsimp only [a] at hs
  linarith only [hs]

/-- For a fixed vertex a given color pair has a shortest cycle in at most
two thirds of all proper colorings. The girth may be odd or even. -/
theorem Girth.frequency (hg : Girth g n) (hn : 3 ≤ n)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) :
    3 * ∑ k : Coloring g, short g n v (firstPair k.val) ≤ 2 * Fintype.card (Coloring g) := by
  have hs := switch_count (m := n) (n := n) hl v fun k => hg.exchange_longer hn hl k.property
  linarith only [hs]

#print axioms Girth.frequency

end
end RailBridge.FactorSwap
