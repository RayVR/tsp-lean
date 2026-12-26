import RailCopies
import CapPatterns
import RailPoint

/-!
# A tour from a choice of cap edges

Use each through rail one time. Use two copies of each other rail and each
edge of a minimum completion. The boundary equation makes each degree even.
The completion connects the rail labels. The rails then connect all cities.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]

/-- A cap edge on the cities before contraction. -/
def contact (r : V) (L : I → List V) (A B : Equiv.Perm I) (e : Bool × I) : V × V :=
  if e.1 then (D r L e.2, D r L (B e.2)) else (H r L e.2, H r L (A e.2))

/-- One sum on the rail and cap copies gives the cost and the parity. -/
theorem fixed_walk [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) {J : Type} [Fintype J] [DecidableEq J]
    (tag : J → I × I) (link : J → V × V)
    (hloc : ∀ e, (link e).1 ∈ L (tag e).1 ∧ (link e).2 ∈ L (tag e).2)
    (T : Finset I) (S F : Finset J) (hs : ∀ f : V → ZMod 2,
      (∑ e ∈ S, (f (link e).1 + f (link e).2)) =
        ∑ i ∈ T, (f (H r L i) + f (D r L i)))
    (hconn : Connected tag (S ∪ F)) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c r l r ≤
      (∑ i, line c (L i)) + (∑ i ∈ Tᶜ, line c (L i)) +
        (∑ e ∈ S, c (link e).1 (link e).2) +
        2 * ∑ e ∈ F, c (link e).1 (link e).2 := by
  classical
  let U := (Finset.univ : Finset (RailEdge L)).filter (fun e => e.1 ∈ Tᶜ)
  let E := RailEdge L ⊕ (↥U ⊕ (↥S ⊕ (Bool × ↥F)))
  let ends : E → V × V := Sum.elim (railEnds L)
    (Sum.elim (fun e : ↥U => railEnds L e.val)
      (Sum.elim (fun e : ↥S => link e.val)
        (fun p : Bool × ↥F => link p.2.val)))
  have total {W : Type} [AddCommMonoid W] (b : V → V → W) :
      (∑ e : E, b (ends e).1 (ends e).2) =
        (∑ e, b (railEnds L e).1 (railEnds L e).2) +
        (∑ e, if e.1 ∈ Tᶜ then b (railEnds L e).1 (railEnds L e).2 else 0) +
        (∑ e ∈ S, b (link e).1 (link e).2) +
        ((∑ e ∈ F, b (link e).1 (link e).2) +
         (∑ e ∈ F, b (link e).1 (link e).2)) := by
    simp only [E, ends, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, Fintype.sum_bool, add_assoc]
    rw [sum_coe_sort U (fun e => b (railEnds L e).1 (railEnds L e).2),
      sum_coe_sort S (fun e => b (link e).1 (link e).2),
      sum_coe_sort F (fun e => b (link e).1 (link e).2)]
    simp only [U, sum_filter]
  have heven (f : V → ZMod 2) :
      (∑ e, (f (ends e).1 + f (ends e).2)) = 0 := by
    have two : ∀ a : ZMod 2, a + a = 0 := by decide
    have hall := sum_railEdges_parity L f (fun i => Nat.le_of_succ_le (hL i)) r Finset.univ
    simp only [mem_univ, if_true] at hall
    have hcap : (∑ e ∈ S, (f (link e).1 + f (link e).2)) =
        ∑ i ∈ T, (f ((L i).headD r) + f ((L i).getLast?.getD r)) := by
      exact hs f
    rw [total (fun x y => f x + f y), hall, sum_railEdges_parity L f (fun i => Nat.le_of_succ_le (hL i)) r,
      hcap, two, add_zero, add_assoc, add_comm (∑ i ∈ Tᶜ, _), sum_add_sum_compl, two]
  have connected (f : V → Bool) (hf : ∀ e, f (ends e).1 = f (ends e).2) :
      ∀ i j, f i = f j := by
    have rail := eq_head_of_eq_railEnds L f r (fun e => hf (.inl e))
    have cap (e : J) (he : e ∈ S ∪ F) :
        f (link e).1 = f (link e).2 := by
      rcases mem_union.mp he with h | h
      · exact hf (.inr (.inr (.inl ⟨e, h⟩)))
      · exact hf (.inr (.inr (.inr (false, ⟨e, h⟩))))
    have const : ∀ i j, f (H r L i) = f (H r L j) := by
      apply hconn (fun i => f (H r L i))
      intro e he
      exact (rail _ _ (hloc e).1).symm.trans ((cap e he).trans (rail _ _ (hloc e).2))
    intro u v
    obtain ⟨i, hi⟩ := hcover u
    obtain ⟨j, hj⟩ := hcover v
    exact (rail i u hi).trans ((const i j).trans (rail j v hj).symm)
  obtain ⟨l, hl, hcost⟩ := parity_tour r ends heven connected
  refine ⟨l, hl, fun c hc h0 ht => ?_⟩
  have hle := hcost c hc h0 ht
  have hall := sum_railEdges L c Finset.univ
  simp only [mem_univ, if_true] at hall
  rw [total, hall, sum_railEdges, ← two_mul] at hle
  exact hle

/-- Two copies of a minimum completion give a tour by metric shortcuts. -/
theorem walk_bound [Fintype V] [DecidableEq V] [Nontrivial V]
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) {J : Type} [Fintype J] [DecidableEq J]
    (tag : J → I × I) (link : J → V × V)
    (hloc : ∀ e, (link e).1 ∈ L (tag e).1 ∧ (link e).2 ∈ L (tag e).2)
    (hall : Connected tag Finset.univ)
    (m : ℝ) (hmin : ∀ a l, IsTour a l → m ≤ pathCost c a l a)
    (T : Finset I) (S : Finset J) (hs : ∀ f : V → ZMod 2,
      (∑ e ∈ S, (f (link e).1 + f (link e).2)) =
        ∑ i ∈ T, (f (H r L i) + f (D r L i))) :
    let w := fun e => c (link e).1 (link e).2
    m ≤ (∑ i, line c (L i)) + (∑ i ∈ Tᶜ, line c (L i)) +
      (∑ e ∈ S, w e) + 2 * fee tag w S := by
  intro w
  obtain ⟨F, hconn, heq⟩ := fee_attained (w := w) (X := S) hall
  obtain ⟨l, hl, hle⟩ := fixed_walk r L hcover hL tag link hloc T S F hs hconn
  rw [heq]
  exact (hmin r l hl).trans (hle c hc h0 ht)

#print axioms fixed_walk
#print axioms walk_bound

end
end RailBridge
