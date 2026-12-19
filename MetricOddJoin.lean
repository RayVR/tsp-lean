import TerminalJoin
import ParityTour
import AverageRepair
import BridgeExchange

/-!
# Tour distributions from parity correction

A connected multigraph needs a correction only at cuts with odd multiplicity.
The join distribution gives one tour distribution for all metrics.
-/

namespace FractionalCuts

open Finset TSPRealTours RailBridge

variable {W : Type} [Fintype W] [DecidableEq W]

section

variable [Nontrivial W] {E : Type} [Fintype E]

theorem odd_tour_law (d : E → W × W)
    (hc : ∀ f : W → Bool, (∀ e, f (d e).1 = f (d e).2) → ∀ i j, f i = f j)
    (z : W → W → ℝ) (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0)
    (hp : ∀ i j, 0 ≤ z i j)
    (hcut : ∀ g : W → Bool, Odd (univ.filter fun e => g (d e).1 ≠ g (d e).2).card →
      2 ≤ cutWeight z (univ.filter fun v => g v))
    (r : W) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (l : I → List W),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : W → W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, p i * pathCost c r (l i) r) ≤ (∑ e, c (d e).1 (d e).2) + objective c z / 2 := by
  classical
  obtain ⟨S,_,hS,hodd⟩ := odd_endpoint_set d
  have hmin (U : Finset W) (hu : Odd (U ∩ S).card) : 2 ≤ cutWeight z U := by
    have h := hcut (fun v => decide (v ∈ U)) ((hodd U).mp hu)
    simpa using h
  obtain ⟨I,_,p,J,hJ,a,hp',h1,_,hpar,hprice⟩ := terminal_join S z hs hd hp hmin
  let ends (i : I) : E ⊕ J i → W × W := Sum.elim d (a i)
  have heven (i : I) (f : W → ZMod 2) :
      (∑ e, (f (ends i e).1 + f (ends i e).2)) = 0 := by
    simp only [Fintype.sum_sum_type,ends,Sum.elim_inl,Sum.elim_inr,hpar,hS]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
  choose l hl hm using fun i => parity_tour r (ends i) (heven i)
    (fun f hf => hc f fun e => hf (.inl e))
  refine ⟨I,inferInstance,p,l,hp',h1,hl,?_⟩
  intro c cs cz ct
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i c cs cz ct) (hp' i)).trans_eq ?_
  simp only [Fintype.sum_sum_type, ends, Sum.elim_inl, Sum.elim_inr, mul_add, sum_add_distrib]
  rw [← sum_mul,h1,one_mul,hprice c cs cz]

/-- Some tour costs no more than the mean cost. -/
theorem odd_cut_tour (d : E → W × W)
    (hc : ∀ f : W → Bool, (∀ e, f (d e).1 = f (d e).2) → ∀ i j, f i = f j)
    (z : W → W → ℝ) (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0)
    (hp : ∀ i j, 0 ≤ z i j)
    (hcut : ∀ g : W → Bool, Odd (univ.filter fun e => g (d e).1 ≠ g (d e).2).card →
      2 ≤ cutWeight z (univ.filter fun v => g v))
    (r : W) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q s, c p s ≤ c p q + c q s) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (∑ e, c (d e).1 (d e).2) + objective c z / 2 := by
  obtain ⟨I,_,p,l,hp',h1,hl,hm⟩ := odd_tour_law d hc z hs hd hp hcut r
  obtain ⟨i,hi⟩ := AverageRepair.exists_le_weighted_average
    (f := fun i => pathCost c r (l i) r) hp' h1
  exact ⟨l i,hl i,hi.trans (hm c cs cz ct)⟩

end

/-- Repair a connected edge set at a cost of at most half the subtour objective. -/
theorem metric_parity_tour [Nontrivial W] {x : W → W → ℝ} (hx : SubtourFeasible x)
    (T : Finset (W × W)) (hT : Connected id T) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q s, c p s ≤ c p q + c q s) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (∑ e ∈ T, c e.1 e.2) + objective c x / 2 := by
  have hmin (g : W → Bool)
      (hodd : Odd (univ.filter fun e : ↥T => g e.val.1 ≠ g e.val.2).card) :
      2 ≤ cutWeight x (univ.filter fun v => g v) := by
    obtain ⟨e,he⟩ := card_pos.mp hodd.pos
    have h := (mem_filter.mp he).2
    apply hx.subtour
    · by_contra hempty
      have hall (p) : g p = false :=
        Bool.eq_false_iff.mpr fun ht => hempty ⟨p,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
      exact h ((hall _).trans (hall _).symm)
    · intro hfull
      have hall (p) : g p = true := by
        have : p ∈ univ.filter fun v => g v := by rw [hfull]; simp
        exact (mem_filter.mp this).2
      exact h ((hall _).trans (hall _).symm)
  obtain ⟨l,hl,hl'⟩ := odd_cut_tour (fun e : ↥T => e.val)
    (fun f hf => hT f fun e h => hf ⟨e,h⟩) x hx.symm hx.diag_zero hx.nonneg hmin r c cs cz ct
  rw [sum_coe_sort T (fun e => c e.1 e.2)] at hl'
  exact ⟨l,hl,hl'⟩

#print axioms odd_tour_law
#print axioms odd_cut_tour
#print axioms metric_parity_tour

end FractionalCuts
