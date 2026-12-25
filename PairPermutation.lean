import ClassSigns
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.IntUnitsPower

/-!
# The permutation sign for three ordered pairs

The permutation sends each matching index to its position among the three pairs.
The order inside each pair is increasing. An inversion can only occur between pairs.
-/

namespace RailBridge.CycleClasses

open Finset Equiv

local notation "𝔽" => ZMod 2

/-- The first coordinate is the edge number. The second is the position in its pair. -/
def position : Fin 6 ≃ Fin 3 × Fin 2 := (finProdFinEquiv (m := 3) (n := 2)).symm

def inPair (p : Perm (Fin 6)) (i : Fin 3) (u : Fin 6) : 𝔽 :=
  if (position (p u)).1 = i then 1 else 0

theorem inPair_card (p : Perm (Fin 6)) (i : Fin 3) :
    (univ.filter fun u => inPair p i u = 1).card = 2 := by
  refine Eq.trans ?_ (show (univ : Finset (Fin 2)).card = 2 by simp)
  refine card_bij' (fun u _ => (position (p u)).2)
    (fun j _ => p.symm (position.symm (i,j))) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro j _
    simp [inPair]
  · intro u hu
    have he : (position (p u)).1 = i := by simpa [inPair] using hu
    change p.symm (position.symm (i,(position (p u)).2)) = u
    rw [← he,Prod.mk.eta,symm_apply_apply,symm_apply_apply]
  · intro j _
    simp

theorem inPair_sum (p : Perm (Fin 6)) :
    inPair p 0 + inPair p 2 + inPair p 1 = 1 := by
  funext u
  simp only [Pi.add_apply,inPair,Pi.one_apply]
  exact (show ∀ i : Fin 3, (if i = 0 then (1 : 𝔽) else 0) + (if i = 2 then 1 else 0) +
    (if i = 1 then 1 else 0) = 1 by decide) _

private theorem earlier_expansion (x y : Fin 6 → 𝔽) :
    earlier x y = ∑ u, ∑ v ∈ Ioi u, x u * y v := by
  rw [earlier,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [← sum_filter]
  have he : univ.filter (fun v => u < v) = Ioi u := by ext; simp
  rw [he]

private theorem inversions (i j : Fin 3) :
    ((if i = 2 then (1 : 𝔽) else 0) * (if j = 1 then 1 else 0) +
     (if i = 1 then 1 else 0) * (if j = 0 then 1 else 0) +
     (if i = 2 then 1 else 0) * (if j = 0 then 1 else 0)) = if j < i then 1 else 0 := by
  revert i j
  decide

theorem sign_of_pairs (p : Perm (Fin 6))
    (hs : ∀ u v, u < v → (position (p u)).1 = (position (p v)).1 → p u < p v) :
    Additive.ofMul (Perm.sign p) =
      pairSign (inPair p 2) (inPair p 1) (inPair p 0) • Additive.ofMul (-1 : ℤˣ) := by
  have ho : ∀ x y : Fin 6, (position x).1 < (position y).1 → x < y := by decide
  rw [p.sign_eq_prod_prod_Ioi,pairSign]
  simp only [ofMul_prod,earlier_expansion,← sum_add_distrib,sum_smul]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v hv
  simp only [inPair,inversions]
  by_cases h : (position (p v)).1 < (position (p u)).1
  · rw [if_pos h,if_neg (not_lt.mpr (ho _ _ h).le),one_smul]
  have hh : p u < p v := (le_of_not_gt h).eq_or_lt.elim
    (hs u v (mem_Ioi.mp hv)) (ho _ _)
  rw [if_pos hh,if_neg h,zero_smul]
  rfl

#print axioms sign_of_pairs

end RailBridge.CycleClasses
