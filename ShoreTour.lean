import ShoreRoot
import ParityTour
import RegularGraphPoint

/-!
# A metric tour from a terminal graph and a root

A surjective map gives one city to each vertex. All copies of one city can have distance zero.
-/
namespace CutParityLaw

open Finset

noncomputable section

open RailBridge TSPRealTours FractionalCuts

variable {V E U : Type} [Fintype E] [Fintype U] [DecidableEq U] [Nontrivial U]

/-- A connected even copy family gives a metric tour with maximum cost equal to the edge price. -/
theorem copies_tour (d : E → V × V) (m : E → ℕ)
    (hc : Connected d (univ.filter fun e => 0 < m e))
    (he : ∀ f, Even (crossing d m f))
    (b : V → U) (hb : Function.Surjective b) (r : U) :
    ∃ l, IsTour r l ∧ ∀ c : U → U → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c r l r ≤ price (fun e => c (b (d e).1) (b (d e).2)) m := by
  classical
  let t : (Σ e, Fin (m e)) → U × U := fun x => (b (d x.1).1,b (d x.1).2)
  have hconn (f : U → Bool) (hf : ∀ x, f (t x).1 = f (t x).2) (i j : U) : f i = f j := by
    obtain ⟨u,rfl⟩ := hb i
    obtain ⟨v,rfl⟩ := hb j
    apply hc (f ∘ b) _ u v
    intro e hm
    exact hf ⟨e,0,(mem_filter.mp hm).2⟩
  have hpar (f : U → ZMod 2) : ∑ x, (f (t x).1 + f (t x).2) = 0 := by
    let z (v : V) := decide (f (b v) = 0)
    have heq (u v : V) :
        f (b u) + f (b v) = if z u ≠ z v then 1 else 0 := by
      have hall : ∀ x y : ZMod 2, x + y =
          if decide (x = 0) ≠ decide (y = 0) then 1 else 0 := by decide
      exact hall _ _
    have h := (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mpr
      (even_iff_two_dvd.mp (he z))
    rw [Fintype.sum_sigma]
    rw [crossing,Nat.cast_sum] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro e _
    simp [t,heq,mul_ite]
  obtain ⟨l,hl,hcost⟩ := parity_tour r t hpar hconn
  refine ⟨l,hl,fun c hs hz ht => (hcost c hs hz ht).trans_eq ?_⟩
  rw [Fintype.sum_sigma]
  simp [t,price,mul_comm]

/-- A `Terminal` graph gives a metric tour. Each internal edge has coefficient `2 / 3` and each root edge has coefficient `1 / 2`. -/
theorem Terminal.four_thirds {g : E → V × V} {a : Fin 4 → V} (ht : Terminal g a)
    (b : Option V → U) (hb : Function.Surjective b) (r : U)
    (c : U → U → ℝ) (hsym : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0) (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3) *
      objective c (graphPoint 4 (fun e =>
        (b (close g a e).1,b (close g a e).2))) -
        (1 / 6) * ∑ j, c (b (some (a j))) (b none) := by
  have hn (i j) : 0 ≤ c i j := by
    have h := htri i j i
    rw [hz,hsym j i] at h
    linarith
  obtain ⟨m,hc,he,hprice⟩ := ht.close_walk
    (fun e => c (b (close g a e).1) (b (close g a e).2)) (fun e => hn _ _)
  obtain ⟨l,hl,hcost⟩ := copies_tour (close g a) m hc he b hb r
  refine ⟨l,hl,(hcost c hsym hz htri).trans (hprice.trans_eq ?_)⟩
  rw [graphPoint_cost _ _ c hsym]
  change _ - (1 / 6) * ∑ j, c (b (some (a j))) (b none) = _
  push_cast
  ring

#print axioms copies_tour
#print axioms Terminal.four_thirds

end
end CutParityLaw
