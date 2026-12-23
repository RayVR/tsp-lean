import TerminalSearch.Tiers
import TerminalSearch.TierPrices
import TerminalSearch.RowLaw
import TerminalSearch.RowPrice
import ManyPairs.RateTours

/-!
# Common walks for arbitrarily many price levels
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}


variable [Nontrivial V] {r : V} {l : V → ℝ}

/-- Every nonempty set of lower levels is connected by active edges.
One list works for all prices that preserve this order. -/
theorem tier_walks (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hmin : ∀ v, l r ≤ l v)
    (hj : ∀ v, Joins g P (univ.filter fun u => l u ≤ l v)) :
    ∃ A R : Finset E, R ⊆ A ∧ ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧ (∀ i, Connected g (X i ∪ R)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ A then 2 else 1)) ∧
      (∀ v, (∑ i, portCharge (X i ∩ star g v).card) ≤ 3*q) ∧
      ∀ p : V → ℝ, (∀ u v, l u ≤ l v → p u ≤ p v) → (∀ v, 0 ≤ p v) →
        ∀ w : E → ℝ, (∀ e ∈ P, w e ≤ max (p (g e).1) (p (g e).2)) →
        2 * ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e) + 4 * p r ≤
          ∑ e, tierPrice l p (e ∈ P) (g e).1 (g e).2 := by
  have hdown : ∀ v ∈ univ, v ≠ r → ∀ u, l u ≤ l v → u ∈ univ :=
    fun _ _ _ u _ => mem_univ u
  obtain ⟨A,R,L,_,hr,hm,hu,hc,hprice⟩ := tier_choices hg hl hmin hj (mem_univ r) hdown
  let v (j : ↥L) := j.val.1
  let M (j : ↥L) := j.val.2
  have hconnect (X : Finset E) (he : EvenState g X) (hh : ∀ j, (X ∩ M j).Nonempty) :
      Connected g (X ∪ R) := by
    intro f hf i j
    apply joins_lower (mem_univ r) hmin hdown hj i (mem_univ _) j (mem_univ _) f
    exact hc X he (fun j h => hh ⟨j,h⟩) f
      (fun e h => hf e (mem_union_left _ h)) (fun e h => hf e (mem_union_right _ h))
  obtain ⟨q,hq,X,he,ht,hf,hport⟩ := tier_rows hg hl A R hr v M
    (fun j => (hm j.val j.property).2)
    (fun i j h => Subtype.ext (hu _ i.property _ j.property h)) hconnect
  refine ⟨A,R,hr,q,hq,X,he,ht,hf,hport,?_⟩
  intro p hm hp w hw
  exact (add_le_add (hprice p hm hp w hw) le_rfl).trans (tier_total hg hl P l p r (hp r))

#print axioms tier_walks

/-- The same inequalities include the vertex charges for substitution. -/
theorem tier_paid (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hmin : ∀ v, l r ≤ l v)
    (hj : ∀ v, Joins g P (univ.filter fun u => l u ≤ l v))
    (p : V → ℝ) (hm : ∀ u v, l u ≤ l v → p u ≤ p v) (hp : ∀ v, 0 ≤ p v)
    (w : E → ℝ) (hw : ∀ e ∈ P, w e ≤ max (p (g e).1) (p (g e).2))
    (t : ℝ) (hb : (∑ e, tierPrice l p (e ∈ P) (g e).1 (g e).2) + 2*t ≤
      2 * (∑ e, w e) + 4*p r) :
    PaidWalks g w t := by
  obtain ⟨A,R,hr,q,hq,X,he,hc,hf,hport,hprice⟩ := tier_walks hg hl hmin hj
  intro s hs
  obtain ⟨Y,F,hl',hy,hc',h⟩ := paid_of_tier_rows hl hq hr hf he hc hport w s hs
  refine ⟨Y,F,hl',hy,hc',?_⟩
  linarith only [hprice p hm hp w hw,hb,h]

#print axioms tier_paid



open FractionalCuts TSPRealTours

/-- Insert a tree of priced atoms into an exterior with any number of price levels.
The exterior pays each cut edge. The reserve is unchanged. -/
theorem tier_splice {S : Finset V} (s : S) (a : ↥(Sᶜ))
    {c : V → V → ℝ} (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    {d : ℝ} (hi : AtomPricing (sideGraph g S) none
      (fun e => if e ∈ inside g S then c (g e).1 (g e).2 else 0) d)
    (hg : Quartic (sideGraph g Sᶜ)) (t : ℝ) :
    let D := {e : E // (sideGraph g Sᶜ e).1 ≠ (sideGraph g Sᶜ e).2}
    let G := fun e : D => sideGraph g Sᶜ e.val
    let w := fun e : D => if e.val ∈ inside g S then 0 else c (g e.val).1 (g e.val).2
    ∀ (P : Finset D) (r : Option ↥(Sᶜ)) (l p : Option ↥(Sᶜ) → ℝ),
      (∀ v, l r ≤ l v) →
      (∀ v, Joins G P (univ.filter fun u => l u ≤ l v)) →
      (∀ u v, l u ≤ l v → p u ≤ p v) → (∀ v, 0 ≤ p v) →
      (∀ e ∈ P, w e ≤ max (p (G e).1) (p (G e).2)) →
      (∑ e, tierPrice l p (e ∈ P) (G e).1 (G e).2) + 2*t ≤
        2 * (∑ e, w e) + 4*p r →
      ∃ L, IsTour o L ∧ 3 * pathCost c o L o + t ≤ 4 * objective c (graphPoint 4 g) := by
  intro D G w P r l p hmin hj hm hp hw hb
  haveI : Nonempty ↥(Sᶜ) := ⟨a⟩
  have h := tier_paid (trim_quartic hg) (fun e => e.property) hmin hj p hm hp w hw t hb
  have ho := paid_of_trim (g := sideGraph g Sᶜ)
    (w := fun e => if e ∈ inside g S then 0 else c (g e).1 (g e).2)
    (exterior_loop_zero cz) h
  obtain ⟨hd,hc⟩ := hi.charged
  exact (PaidWalks.splice (w := fun e => c (g e).1 (g e).2) s a hd hc ho).tour o cs cz ct

#print axioms tier_splice

end
end RailBridge.Paired
