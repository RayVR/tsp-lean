import FiveBridgeMean
import ScheduledTours

/-!
# A fixed tour list with nonuniform rail costs

Each specified perfect matching occurs in the same number of rows.
The coefficient of each rail cost is one plus its frequency in the list of matchings.
-/

namespace CircuitSwitch
open Finset RailBridge RailMixture TSPRealTours

variable {I E W : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Nontrivial W]
    (p : (E × Bool) ≃ (I × Fin 5))
    (C : Equiv.Perm (E × Bool)) (hc : ∀ z, p (C z) = ((p z).1,(p z).2 + 1))
    (hs : Simple (fun z => (p z).1)) (ha : After (fun z => (p z).1) ∅)

include hc hs ha

/-- One list of tours has the stated bound for each symmetric metric. -/
theorem pentagon_tours {J : Type} [Fintype J] [Nonempty J]
    (M : J → Finset E) (hm : ∀ j i, ∃! k : Fin 5, (p.symm (i,k)).1 ∈ M j)
    (u : E → ℝ)
    (hf : ∀ e, ((univ.filter fun j => e ∈ M j).card : ℝ) = Fintype.card J * u e)
    (hcap : ∀ e, u e ≤ 1/3)
    (hadj : ∀ i k, let v := fun l => u (p.symm (i,l)).1
      1/3 ≤ v k + v (k+1) ∧ v k + v (k+1) ≤ 1/2)
    (r : W) (L : E → List W) (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (l : K → List W), (∀ b, IsTour r (l b)) ∧
      ∀ c : W → W → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v z, c u z ≤ c u v + c v z) →
      (∑ b, pathCost c r (l b) r) ≤ (Fintype.card K : ℝ) *
        ((∑ e, (1 + u e) * line c (L e)) + 2/3 * portSum r L C c) := by
  obtain ⟨e,_⟩ := hcover r
  letI : Nonempty I := ⟨(p (e,false)).1⟩
  have hh (j i) : ∃ k, ∀ l, (p.symm (i,l)).1 ∈ M j ↔ l = k := by
    obtain ⟨a,he,hu⟩ := hm j i
    exact ⟨a,fun l => ⟨hu l,fun h => h ▸ he⟩⟩
  choose a hmark using hh
  obtain ⟨t,ht,d,F,hconn,hside⟩ := pentagon_schedule p hs ha M a hmark u hf hcap hadj
  have hc' (j i k) : C (rotate p (a j) (i,k)) = rotate p (a j) (i,k+1) := by
    apply p.injective
    rw [hc]
    simp [rotate,add_assoc]
  obtain ⟨l,hl,hcost⟩ := schedule_tours C (fun j => rotate p (a j)) M hc'
    (fun j => rotate_marked p (a j) (hmark j)) d F hconn hside r L hcover hL
  letI : NeZero (3*t) := ⟨by omega⟩
  refine ⟨Fin (3*t) × J,inferInstance,inferInstance,fun b => l b.1 b.2,
    fun b => hl b.1 b.2,fun c cs cz ct => ?_⟩
  have hrail : (∑ j, ∑ e ∈ M j, line c (L e)) =
      Fintype.card J * ∑ e, u e * line c (L e) := by
    calc
      _ = ∑ j, ∑ e, if e ∈ M j then line c (L e) else 0 := by simp [sum_ite_mem]
      _ = _ := by
        rw [sum_comm,mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul,hf,mul_assoc]
  rw [Fintype.sum_prod_type]
  refine (hcost c cs cz ct).trans (le_of_eq ?_)
  simp only [hrail, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, add_mul,
    one_mul, sum_add_distrib]
  ring

#print axioms pentagon_tours

end CircuitSwitch
