import SquareForest
import BridgeExchange
import SquarePairCost
import MetricOddJoin

/-!
# Tour bound from square weights

Internal fiber edges and outer light edges connect all vertices.
A cut of weight less than two is a union of fibers.
Thus the square table gives a tour that obeys the cost bound.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

section

variable {I W F : Type}

/-- Internal fiber edges and a connected outer set connect all vertices. -/
theorem tower_connected {E : Type} {pi : W → F} (hs : Function.Surjective pi)
    {p : I → F × F} {T : Finset I} (ht : RailBridge.Connected p T)
    (a : E → W × W)
    (ha : ∀ f : W → Bool, (∀ e, f (a e).1 = f (a e).2) → FiberConstant pi f)
    (b : ↥T → W × W) (hb : ∀ i, (pi (b i).1, pi (b i).2) = p i.val)
    (f : W → Bool) (hf : ∀ e, f (Sum.elim a b e).1 = f (Sum.elim a b e).2) :
    ∀ i j, f i = f j := by
  have hfc : FiberConstant pi f := ha f fun e => hf (Sum.inl e)
  let g : F → Bool := fun x => f (hs x).choose
  have hfg (w : W) : g (pi w) = f w := hfc _ _ (hs (pi w)).choose_spec
  have hg : ∀ e ∈ T, g (p e).1 = g (p e).2 := by
    intro e he
    let i : ↥T := ⟨e, he⟩
    have h1 : pi (b i).1 = (p e).1 := congrArg Prod.fst (hb i)
    have h2 : pi (b i).2 = (p e).2 := congrArg Prod.snd (hb i)
    rw [← h1, ← h2, hfg, hfg]
    exact hf (Sum.inr i)
  intro i j
  rw [← hfg i, ← hfg j]
  exact ht g hg (pi i) (pi j)

/-- The fiber cut count of internal and outer edges is equal to the outer cut count. -/
theorem tower_count {E : Type} [Fintype E] {pi : W → F} {p : I → F × F} {T : Finset I}
    (a : E → W × W) (ha : ∀ e, pi (a e).1 = pi (a e).2)
    (b : ↥T → W × W) (hb : ∀ i, (pi (b i).1, pi (b i).2) = p i.val)
    (f : F → Bool) :
    (univ.filter fun e => f (pi (Sum.elim a b e).1) ≠ f (pi (Sum.elim a b e).2)).card =
      (T.filter fun i => f (p i).1 ≠ f (p i).2).card := by
  rw [card_filter, card_filter, Fintype.sum_sum_type]
  have hleft :
      (∑ e : E, if f (pi (Sum.elim a b (Sum.inl e)).1) ≠
          f (pi (Sum.elim a b (Sum.inl e)).2) then 1 else 0) = 0 := by
    simp [ha]
  have hright :
      (∑ i : ↥T, if f (pi (Sum.elim a b (Sum.inr i)).1) ≠
          f (pi (Sum.elim a b (Sum.inr i)).2) then 1 else 0) =
        ∑ i ∈ T, if f (p i).1 ≠ f (p i).2 then 1 else 0 := by
    have heq :
        (∑ i : ↥T, if f (pi (Sum.elim a b (Sum.inr i)).1) ≠
            f (pi (Sum.elim a b (Sum.inr i)).2) then 1 else 0) =
          ∑ i : ↥T, if f (p i.val).1 ≠ f (p i.val).2 then 1 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      have h1 : pi (b i).1 = (p i.val).1 := congrArg Prod.fst (hb i)
      have h2 : pi (b i).2 = (p i.val).2 := congrArg Prod.snd (hb i)
      simp [h1, h2]
    rw [heq]
    exact sum_coe_sort T fun i => if f (p i).1 ≠ f (p i).2 then 1 else 0
  rw [hleft, zero_add, hright]

#print axioms tower_connected
#print axioms tower_count

end

variable {I W F : Type} [Fintype I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hcomm hv hw

/-- Each index in `T` supplies one copy of the corresponding quotient edge.
Only the parity of the resulting outer cut counts matters for the correction. -/
theorem square_odd_lift (k : ℕ) (hk : 0 < k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    {B : Type} (idx : B → I) (T : Finset B)
    (hT : RailBridge.Connected (fun z => squareEnds v pi (idx z)) T)
    (j : I → ℝ) (hj : ∀ i, 0 ≤ j i) (hj' : ∀ i, j i ≤ 1/2)
    (hodd : ∀ g : F → Bool,
      Odd (T.filter fun z => g (squareEnds v pi (idx z)).1 ≠ g (squareEnds v pi (idx z)).2).card →
      1 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then j i else 0)
    [Nontrivial W] (r : W) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p)
    (cz : ∀ p, c p p = 0) (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (∑ p, c p (M p)) / 2 + (1 - 1/(k : ℝ)) * (∑ i, ∑ b, c (v (i,b,false)) (v (i,b,true))) +
      (∑ z ∈ T, ∑ a, c (v (idx z,false,a)) (v (idx z,true,a))) / 2 +
      objective c (squareTable v M H L j) / 2 := by
  obtain ⟨E, hE, d, hdpi, hdconn, hdcost⟩ :=
    square_forest hM hMi hHi hc hv k hk hcut hsize c cs
  obtain ⟨b, hbpi, hbcost⟩ := square_light_edges hHi hv idx T c
  obtain ⟨bh, bl⟩ := square_constants hv hw j
  have hconn : ∀ f : W → Bool,
      (∀ e, f (Sum.elim d b e).1 = f (Sum.elim d b e).2) → ∀ p q, f p = f q :=
    tower_connected hs hT d hdconn b hbpi
  have hsymm : ∀ p q, squareTable v M H L j p q = squareTable v M H L j q p :=
    var_table_symm hM hH hL bh bl
  have hdiag : ∀ p, squareTable v M H L j p p = 0 :=
    fun p => table_diag _ hM.2 hH.2 hL.2 p
  have hnonneg : ∀ p q, 0 ≤ squareTable v M H L j p q :=
    fun p q => table_nonneg (hj _) (by linarith [hj' (v.symm p).1]) p q
  have hodd_cut : ∀ f : W → Bool,
      Odd (univ.filter fun e => f (Sum.elim d b e).1 ≠ f (Sum.elim d b e).2).card →
      2 ≤ cutWeight (squareTable v M H L j) (univ.filter fun p => f p) := by
    intro f hf
    rcases square_cut_cases hM hH hL hMi hHi he hc hcomm hv hw j hj hj'
        (univ.filter fun p => f p) with hge | ⟨g, hg⟩
    · exact hge
    · have hfg : ∀ p, f p = g (pi p) := by
        intro p
        have hp : g (pi p) = true ↔ f p = true := by simpa using hg p
        cases hfp : f p <;> cases hgp : g (pi p) <;> simp_all
      have hset : (univ.filter fun p => f p) = (univ.filter fun p => g (pi p)) := by
        ext p
        simp [hfg p]
      have hcard :
          (univ.filter fun e => f (Sum.elim d b e).1 ≠ f (Sum.elim d b e).2).card =
            (T.filter fun z => g (squareEnds v pi (idx z)).1 ≠ g (squareEnds v pi (idx z)).2).card := by
        simp_rw [hfg]
        exact tower_count (p := fun z => squareEnds v pi (idx z)) d hdpi b hbpi g
      have h1 := hodd g (hcard ▸ hf)
      rw [hset, square_outer_cut hMi hHi hv hw]
      have h2 :
          (∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then 2 * j i else 0) =
            2 * ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then j i else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      linarith
  obtain ⟨l, hl, hcost⟩ := odd_cut_tour (Sum.elim d b) hconn
    (squareTable v M H L j) hsymm hdiag hnonneg hodd_cut r c cs cz ct
  refine ⟨l, hl, ?_⟩
  rw [Fintype.sum_sum_type] at hcost
  simp only [Sum.elim_inl, Sum.elim_inr] at hcost
  linarith

#print axioms square_odd_lift

end FundamentalMatch
