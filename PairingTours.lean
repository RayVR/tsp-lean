import SwitchCost
import CycleTours

/-!
# Exact tour costs from a choice of pairs

Use the two pairs at each site, together with all fixed edges.
A degree identity suffices for the parity test. If the result is connected,
one tour has exactly the same edge counts.
-/

namespace CircuitSwitch

open Finset TSPRealTours SquareAxes

noncomputable section

variable {V I F : Type} [Fintype V] [Fintype I] [Fintype F]

/-- A site contributes the two selected edges. -/
def pairPrice (v : Fin 4 → V) (b : Bool) (c : V → V → ℝ) : ℝ :=
  if b then c (v 0) (v 1) + c (v 2) (v 3) else c (v 0) (v 3) + c (v 2) (v 1)

/-- The total cost includes all the fixed edges. -/
def pairedCost (r : I → Fin 4 → V) (e : F → V × V) (b : I → Bool) (c : V → V → ℝ) : ℝ :=
  (∑ k, c (e k).1 (e k).2) + ∑ i, pairPrice (r i) (b i) c

variable {r : I → Fin 4 → V} {e : F → V × V}

omit [Fintype V] in
theorem pairPrice_potential (v : Fin 4 → V) (b : Bool) (p : V → ℝ) :
    pairPrice v b (fun u w => p u + p w) = ∑ j, p (v j) := by
  cases b <;> rw [Fin.sum_univ_four] <;> simp only [pairPrice,if_true,Bool.false_eq_true,
    if_false] <;> ring

/-- Degree two gives the parity condition for the choice of pairs. -/
theorem balanced_of_degrees (b : I → Bool)
    (hd : ∀ p : V → ℝ, pairedCost r e b (fun u v => p u + p v) = 2 * ∑ v, p v) :
    Balanced r e := by
  intro f hf
  have h := hd (fun v => bit (f v))
  unfold Fixed at hf
  simp only [pairedCost,pairPrice_potential,hf] at h
  have hn : (∑ k, (bit (f (e k).2) + bit (f (e k).2))) + ∑ i, ones (f ∘ r i) =
      2 * ∑ v, bit (f v) := by
    unfold ones
    simp only [Function.comp_apply]
    exact_mod_cast h
  rw [sum_add_distrib] at hn
  rw [Nat.even_iff]
  omega

omit [Fintype V] in
private theorem price_base (b : I → Bool) (c : V → V → ℝ) :
    (∑ k ∈ base F I, c (ends r e b k).1 (ends r e b k).2) = pairedCost r e b c := by
  classical
  rw [base,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Sum.inl_ne_inr,not_false_eq_true,implies_true,if_true,Sum.inr.injEq,ne_eq,
    not_true_eq_false,not_forall,not_not,ends,Fintype.sum_bool]
  simp [pairedCost,ends]
  refine sum_congr rfl fun i _ => ?_
  cases h : b i <;> simp [pairPrice,h,add_comm]

variable [DecidableEq V] [Nontrivial V]

/-- If the paired edges connect all the vertices, they form a tour. -/
theorem Joined.tour {b : I → Bool} (h : Joined r e b)
    (hd : ∀ p : V → ℝ, pairedCost r e b (fun u v => p u + p v) = 2 * ∑ v, p v)
    (he : ∀ k, (e k).1 ≠ (e k).2) (hr : ∀ i, Function.Injective (r i)) (a : V) :
    ∃ l, IsTour a l ∧ ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      pathCost c a l a = pairedCost r e b c := by
  classical
  let g := fun k : ↥(base F I) => ends r e b k.val
  have hsum (c : V → V → ℝ) :
      (∑ k, c (g k).1 (g k).2) = pairedCost r e b c := by
    rw [← price_base]
    exact sum_coe_sort (base F I) (fun k => c (ends r e b k).1 (ends r e b k).2)
  have hnat (p : V → ℕ) :
      ∑ k, (p (g k).1 + p (g k).2) = 2 * ∑ v, p v := by
    have ht := (hsum (fun u v => (p u : ℝ) + p v)).trans (hd _)
    exact_mod_cast ht
  have hc : Fintype.card ↥(base F I) = Fintype.card V := by
    have h1 := hnat (fun _ => 1)
    simpa [mul_comm] using h1
  have hloop : ∀ k, (g k).1 ≠ (g k).2 := by
    rintro ⟨k | (⟨i,d⟩ | i),_⟩
    · exact he k
    · cases d <;> cases h : b i <;> simp [g,ends,h,(hr i).eq_iff]
    · exact (hr i).ne (by decide : (0 : Fin 4) ≠ 2)
  have heven (p : V → ZMod 2) : (∑ k, (p (g k).1 + p (g k).2)) = 0 := by
    have hp := congrArg (fun z : ℕ => (z : ZMod 2)) (hnat fun v => (p v).val)
    simpa [show (2 : ZMod 2) = 0 by decide] using hp
  have hconn (f : V → Bool) (hf : ∀ k, f (g k).1 = f (g k).2) : ∀ u v, f u = f v :=
    h f (honors_iff.mpr fun k hk => hf ⟨k,hk⟩)
  obtain ⟨l,hl,ho⟩ := RailBridge.Paired.tour_of_edge_count hloop hc a heven hconn
  exact ⟨l,hl,fun c hs => (ho c hs).trans (hsum c)⟩

#print axioms balanced_of_degrees
#print axioms Joined.tour

end
end CircuitSwitch
