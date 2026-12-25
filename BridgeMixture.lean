import BridgeSchedule
import CapExchangeTours
import RepairTours

/-!
# Tour costs for bridges in one direction

Reserve the end steps of each bridge. Select the mergers before the other
exchanges. The extra reservations for mergers cancel their price exactly.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset CircuitSwitch TSPRealTours

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {n k : ℕ}
    {R : Equiv.Perm (I × Bool)}

theorem bridge_mixture (hn : 2 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2))
    (d : J → CapRow R) (T : J → Finset (I × Bool)) (t : I → ℕ) (q : I × Bool → ℕ)
    (hjoin : ∀ j, Minimal (fun U => Connected (fun p => (p.1,(R p).1))
      ((univ.filter fun p => (d j).x p + (d j).y p = 1) ∪ U)) (T j))
    (hend : ∀ j, ∀ p ∈ ends R (T j), (d j).y p = 0)
    (hsep : ∀ j, ∀ p ∈ T j, R p ∉ T j)
    (hu : ∀ i, ∑ j, (d j).u i = 6*k + 6*t i)
    (ht : ∀ i, 2*t i ≤ k) (hq : ∀ p, q p ≤ 2*t p.1)
    (hx : ∀ p, ∑ j, (d j).x p = 3*k + 3*q p)
    (hy : ∀ p, (∑ j, ((d j).y p + if p ∈ ends R (T j) then 1 else 0)) + 3*t p.1 = 3*k) :
    ∃ l : J → List (City I (n+2)), (∀ j, IsTour r (l j)) ∧
      ∀ c, (∀ u v, c u v = c v u) → (∑ j, pathCost c r (l j) r) =
        (∑ i, ((∑ j, (d j).price c i) +
          ∑ a ∈ range (n+2), (demand n (t i) (fun b => q (i,b)) a : ℝ) * shift R c i a)) +
        ∑ p, (copies T p : ℝ) * pairDelta (bridgeSite R n p) c := by
  classical
  choose S hs hp hcnt using fun i => bridge_reserve hn d T i (t i) (fun b => q (i,b))
    (hu i) (ht i) (fun b => hq (i,b)) (fun b => hx (i,b)) (fun b => hy (i,b))
  choose F hF htour using fun j => (d j).tours hR r (T j) (hjoin j) (hend j) (hsep j)
    (fun i => S i j) (fun i => hs i j) (fun i => hp i j)
  let M (i) := univ.filter fun j => i ∈ F j
  have hm (i) : (M i).card ≤ (univ.filter fun j => (d j).merges i).card :=
    card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,hF j i (mem_filter.mp hj).2⟩
  choose B hb hcost using fun i => trim_reserve (S i) (demand n (t i) (fun b => q (i,b)))
    (M i) (hm i) (fun j a ha => (hp i j a ha).1.1) (hcnt i)
  choose l hl ho using fun j => htour j (fun i => B i j) (fun i => hb i j)
  refine ⟨l,hl,fun c hsym => ?_⟩
  simp_rw [fun j => ho j c hsym,add_right_comm (_ - _) (∑ p ∈ T _, _)]
  rw [sum_add_distrib,copies_price]
  congr 1
  rw [sum_add_distrib,sum_sub_distrib]
  conv_lhs =>
    lhs
    lhs
    rw [sum_comm]
  conv_lhs =>
    lhs
    rhs
    rw [sum_comm]
  conv_lhs =>
    rhs
    rw [sum_comm]
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hmer : (∑ j, if i ∈ F j then shift R c i 0 else 0) = (M i).card * shift R c i 0 := by
    rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
  rw [hmer,hcost i (shift R c i)]
  ring

#print axioms bridge_mixture

end RailBridge.Subdivision.Triangles.CapRow
