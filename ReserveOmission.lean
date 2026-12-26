import ReserveParity
import SixTreeTours

/-!
# Three walks from one path

The complement of the path can have any number of components.
The omitted edge must be outside the path. Two paths with
complementary pin pairs permit every omission.
-/

namespace CutParityLaw.Six

open Finset RailBridge FractionalCuts TSPRealTours
noncomputable section

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V} {p : Pattern}

theorem Starts.omit_edge (h : Starts g a p) (hp : p.1 < 3) {d : Fin 4}
    (hd : parity p d = false) : Omits g a d :=
  omit_of_pair p hp d fun f hf _ => by rw [hd]; exact h f hf

/-- Two paths with complementary pin pairs can overlap on internal edges.
They also supply the aligned requests on their common division. -/
theorem triple_of_both {k : Fin 4} (hk : k < 3)
    (h : ∀ s, Starts g a (k,s)) (t : ZMod 2) : TripleRows g a t k := by
  apply TripleRows.of_pair (k,false) hk
  intro f hf _ s
  have he : layout (k,false) f s = layout (k,s) f false := by
    funext i j
    exact (show ∀ k s b i j,
      mask (parity (k,false) j) b (triple s i) = mask (parity (k,s) j) b (triple false i)
      by decide) k s (f j) i j
  rw [he]
  exact h s f hf

variable [DecidableEq E] {L : Finset E}

theorem path_connected (hL : Fills g a p (fun e => (decide (e ∈ L)).toNat)) : Connected g L := by
  have he : (univ.filter fun e => 0 < (decide (e ∈ L)).toNat) = L := by
    ext e
    by_cases h : e ∈ L <;> simp [h]
  exact he ▸ hL.connected

variable [Fintype V] [DecidableEq V]

theorem LeavesTwo.starts (hc : LeavesTwo g a L p 6)
    (hr : RegularShore g a) (hp : p.1 < 3)
    (hL : Fills g a p (fun e => (decide (e ∈ L)).toNat)) : Starts g a p :=
  ((hc.unpriced (path_connected hL) hr hp).first_row hL).prescribes.starts

/-- The same three tours save twice the price of an unused pin in every metric. -/
theorem LeavesTwo.three_tours (hc : LeavesTwo g a L p 6)
    (hr : RegularShore g a) (hp : p.1 < 3)
    (hL : Fills g a p (fun e => (decide (e ∈ L)).toNat))
    {d : Fin 4} (hd : parity p d = false)
    {U : Type} [Fintype U] [DecidableEq U] [Nontrivial U]
    (b : Option V → U) (hb : Function.Surjective b) (r : U) :
    ∃ l : Fin 3 → List U, (∀ i, IsTour r (l i)) ∧
    ∀ c : U → U → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) + 2 * c (b (some (a d))) (b none) ≤
        4 * objective c (graphPoint 4 (fun e =>
          (b (close g a e).1,b (close g a e).2))) :=
  ((hc.starts hr hp hL).omit_edge hp hd).three_tours b hb r

#print axioms triple_of_both
#print axioms LeavesTwo.three_tours

end
end CutParityLaw.Six
