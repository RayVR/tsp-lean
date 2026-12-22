import LiveSplit
import LiveMedian
import PriceAtoms

/-!
# Root prices from two connected colors

Delete the first selected vertex for the sum of the split prices.
For the median inequality, delete its neighbor.
Each of the four edges selects the first vertex with equal probability.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {e : Fin 4 → E} {A B C : V → E}

theorem TwoLive.median (h : TwoLive g) (hg : Quartic g) (he : Ports g e)
    (h6 : SixCuts g)
    (hm : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (hC : ∀ v, C v ∈ star g (some v)) (u v : Fin 4) (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : u ≠ v) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 2/3 ∧ EdgeLaw g A B C e (rootShare u v a b) := by
  have fourth : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∃ k : Fin 3, ∀ z : Fin 4, z = 0 ∨ z = i ∨ z = j ∨ z = k.succ := by decide
  obtain ⟨k,hk⟩ := fourth u v hu hv hne
  obtain ⟨b,hb⟩ := he.ends
  have hj (j) := h (some (b j)) none (by simp)
    (by rw [inter_comm]; exact he.shared (hb j)) _ _ (he.extend_marks hm k)
  choose a hs ht I inst p x hp htot hx hconn hl ha hd hup hf using hj
  letI : ∀ j, Fintype (I j) := inst
  have ha' (j) : ∃ w, a j = some w := by
    cases hw : a j with
    | none => exact (ht j hw.symm).elim
    | some w => exact ⟨w,rfl⟩
  choose d hd' using ha'
  let P := fun t : Σ j, I j => p t.1 t.2 / 4
  let X := fun t : Σ j, I j => x t.1 t.2
  have hP (t) : 0 ≤ P t := div_nonneg (hp _ _) (by norm_num)
  have hT : ∑ t, P t = 1 := by
    simp [Fintype.sum_sigma,P,← sum_div,htot]
  have hX (t) : Parity g (X t) := hx _ _
  have hav (d f) : sep P X d f = (∑ j, sep (p j) (x j) d f) / 4 := by
    simp only [sep,rate,P,X,Fintype.sum_sigma,div_mul_eq_mul_div,← sum_div]
  have hD (w) : sep P X (Option.elim' (e 0) A w) (Option.elim' (e k.succ) B w) = 2/3 := by
    rw [hav]
    simp only [hd,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  obtain ⟨s,t,hs',ht',hst,hprof⟩ := median_masses he hP hT hX (k := k) (hD none)
    (fun q => hf q.1 q.2) hu hv hne hk
  refine ⟨s,t,hs',ht',hst,b 0,_,inferInstance,P,X,hP,hT,hX,?_,
    fun w => (hD (some w)).ge,?_,hprof⟩
  · refine port_mixture (a := d) (p := p) (x := x) hg he h6 hb ?_ hp hx ?_ hl ?_ ?_ ?_ _
    · intro j hj'
      exact hs j (by rw [hd',hj'])
    · exact fun j i c z hz w y => hconn j i c z hz (some w) (some y)
    · intro j i c
      rw [← hd']
      exact ha j i c
    · exact fun j w => marked_absence (hp j) (htot j) (hm w).1 (hm w).2.1 (hd j (some w))
    · exact fun j => marked_root he (htot j) (k := k) (hd j none) (hf j)
  · intro w
    rw [hav]
    have hbnd := sum_le_sum (s := univ) fun j _ => hup j (some w) _ (hm w).1 _ (hC w)
    norm_num at hbnd
    linarith

theorem TwoLive.prices (h : TwoLive g) (hg : Quartic g) (h6 : SixCuts g) : OpenPrices g := by
  obtain ⟨e,he,hm⟩ := number_star _ (hg.degree none)
  have hport : Ports g e := ⟨he,hm⟩
  apply prices_at_ports hg hport
  intro A B C hA
  have hab (v) := And.intro (hA v).1 (And.intro (hA v).2.1 (hA v).2.2.2.1)
  have hc (v) := (hA v).2.2.1
  exact ⟨h.split hg hport hab hc,h.median hg hport h6 hab hc⟩

open FractionalCuts TSPRealTours in
/-- A single hypothesis on connected colors gives a common tour distribution
for all metrics on each half-integral point. -/
theorem half_tours_of_two_live [Nontrivial V] {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (h : ∀ {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
      (G : B → Option W × Option W), 4 ≤ Fintype.card (Option W) →
      Fintype.card (Option W) ≤ Fintype.card V → Quartic G → (∀ e, (G e).1 ≠ (G e).2) →
      SixCuts G → TwoLive G) (r : V) :
    ∃ (I : Type) (_ : Fintype I) (q : I → ℝ) (l : I → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - 2 / (3 * (Fintype.card V : ℝ))) * objective c x :=
  half_tours_of_prices hx hh (fun G h₄ hn hg hne h₆ => (h G h₄ hn hg hne h₆).prices hg h₆) r

#print axioms TwoLive.median
#print axioms TwoLive.prices
#print axioms half_tours_of_two_live

end
end RailBridge.Paired
