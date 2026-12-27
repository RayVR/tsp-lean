import BalancedTurns.Boundary
import BalancedTurns.Degree

/-!
# The boundary in a completed shore

Each temporary edge contributes one binary distance. Deletion of
the two edges costs at most two units on every cut.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

open SixBlock

variable {S : Finset V} {c d e : E} {z : V → Bool}

omit [Fintype V] in
theorem FourLinks.closure_boundary (h : FourLinks g S a b c d) (r : S) (f : V → Bool) :
    boundary (closeLinks g S r a b c d) (fun v => f v.val) =
      boundary (interior (sideGraph g S) r) (fun v => f v.val) +
      jump (f (pin g S a)) (f (pin g S c)) + jump (f (pin g S b)) (f (pin g S d)) := by
  let l (e) := jump (f (closeLinks g S r a b c d e).1.val) (f (closeLinks g S r a b c d e).2.val)
  let k (e) := jump (f (Paired.interior (sideGraph g S) r e).1.val)
    (f (Paired.interior (sideGraph g S) r e).2.val)
  let q (i j) := jump (f (pin g S i)) (f (pin g S j))
  have he (e) : l e = k e + (if e = a then q a c else 0) + (if e = b then q b d else 0) := by
    have ht (e) (he : e ∈ border g S) := linkEnd_val r he
    by_cases ha : e = a
    · subst e
      have ha : a ∈ border g S := by simp [h.cut]
      have hc : c ∈ border g S := by simp [h.cut]
      simp [l,k,q,closeLinks,h.ne.1,ht a ha,ht c hc,interior_at_link r ha,jump]
    by_cases hb : e = b
    · subst e
      have hb : b ∈ border g S := by simp [h.cut]
      have hd : d ∈ border g S := by simp [h.cut]
      simp [l,k,q,closeLinks,ha,ht b hb,ht d hd,interior_at_link r hb,jump]
    simp [l,k,closeLinks,ha,hb]
  change ∑ e, l e = (∑ e, k e) + q a c + q b d
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp

omit [Fintype V] in
theorem FourLinks.lower (h : FourLinks g S a b c d) (r : S)
    (ht : Ten.CutBound (closeLinks g S r a b c d)) (f : V → Bool)
    (hf : PathSubtour.Nonconstant (fun v : S => f v.val)) :
    4 ≤ boundary (interior (sideGraph g S) r) (fun v => f v.val) +
      jump (f (pin g S a)) (f (pin g S c)) + jump (f (pin g S b)) (f (pin g S d)) := by
  rw [← h.closure_boundary r f]
  exact minimum_cut ht _ hf

#print axioms FourLinks.lower


end
end RailBridge.FactorSwap
