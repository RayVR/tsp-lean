import Prescribed.Atom
import Prescribed.Compose
import PriceAtoms

/-!
# One price for each atom in a tree of tight cuts

The root can have four different prices. At a cut, the exterior pays for all
the cut edges. Each atom has its own nonnegative internal price.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}

open FractionalCuts TSPRealTours

/-- A tree of quartic atoms with a fixed price for each set of internal edges.
The current root has no price at this stage. -/
inductive AtomPricing {E : Type} [Fintype E] [DecidableEq E] :
    ∀ {V : Type} [Fintype V] [DecidableEq V], (E → V × V) → V → (E → ℝ) → ℝ → Prop where
  | atom {V : Type} [Fintype V] [DecidableEq V]
      {g : E → V × V} {r : V} {w : E → ℝ} {b : ℝ}
      (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hb : 0 ≤ b)
      (hw : ∀ e, w e = if (g e).1 = (g e).2 ∨ e ∈ star g r then 0 else b) :
      AtomPricing g r w b
  | join {V : Type} [Fintype V] [DecidableEq V]
      {g : E → V × V} {w : E → ℝ} {b d : ℝ} {S : Finset V} (s : S) (a : ↥(Sᶜ))
      (hi : AtomPricing (sideGraph g S) none (fun e => if e ∈ inside g S then w e else 0) d)
      (ho : AtomPricing (sideGraph g Sᶜ) (some a) (fun e => if e ∈ inside g S then 0 else w e) b) :
      AtomPricing g a.val w b

variable {w : E → ℝ} {b : ℝ}

theorem AtomPricing.charged (h : AtomPricing g r w b) :
    0 ≤ b ∧ ChargedWalks g r w b := by
  induction h with
  | atom hg h6 hn hb hw => exact ⟨hb,charged_atom hg h6 hn hb hw⟩
  | join s a _ _ hi ho => exact ⟨ho.1,ChargedWalks.splice s a hi.1 hi.2 ho.2⟩

#print axioms AtomPricing.charged


omit [Fintype V] in
private theorem half_star_price (hg : Quartic g) (r : V) (w : E → ℝ) :
    ∃ P ⊆ star g r, P.card = 2 ∧ 2 * (∑ e ∈ P, w e) ≤ ∑ e ∈ star g r, w e := by
  obtain ⟨Q,hQ,hcard⟩ := exists_subset_card_eq
    (show 2 ≤ (star g r).card by rw [hg.degree]; decide)
  have hs := sum_sdiff (f := w) hQ
  rcases le_total (∑ e ∈ Q, w e) (∑ e ∈ star g r \ Q, w e) with h|h
  · exact ⟨Q,hQ,hcard,by linarith only [h,hs]⟩
  refine ⟨_,sdiff_subset,?_,by linarith only [h,hs]⟩
  rw [card_sdiff hQ,hg.degree,hcard]

/-- A pair with at most half the root cost leaves a reserve of b plus half the root cost. -/
theorem ChargedWalks.cost (hg : Quartic g)
    (h : ChargedWalks g r (fun e => if e ∈ star g r then 0 else w e) b) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      6 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*b +
        (∑ e ∈ star g r, w e) ≤ 4 * ∑ e, w e := by
  obtain ⟨P,hP,hc,hp⟩ := half_star_price hg r w
  obtain ⟨X,F,_,he,hx,hF,ha,hw⟩ :=
    h (fun _ => 0) (fun _ => le_rfl) rfl P hP (by rw [hc]; decide)
  have hsum (A : Finset E) :
      (∑ e ∈ A, if e ∈ star g r then 0 else w e) + (∑ e ∈ A ∩ star g r, w e) =
        ∑ e ∈ A, w e := by
    rw [sum_ite,sum_const_zero,zero_add,← sdiff_eq_filter,← sum_union
      (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2),sdiff_union_inter]
  have hx' := hsum X
  rw [hx] at hx'
  have hf' := hsum F
  rw [disjoint_iff_inter_eq_empty.mp hF,sum_empty,add_zero] at hf'
  have hu := hsum univ
  rw [univ_inter] at hu
  simp only [hc,show portCharge 2 = 0 by decide,zero_mul,sum_const_zero,add_zero,
    Nat.cast_zero,mul_zero] at hw
  obtain ⟨e,heP⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨hd,hr⟩ := mem_inter.mp (hx.symm ▸ heP : e ∈ X ∩ star g r)
  have hconn := attach_star ha hr hd
  rw [sdiff_eq_self_of_disjoint hF] at hconn
  exact ⟨X,F,he,hconn,by linarith only [hp,hw,hx',hf',hu]⟩

#print axioms ChargedWalks.cost


/-- The price may change at each atom. The four edges at r can have distinct prices. -/
theorem AtomPricing.tour [Nontrivial V] (hg : Quartic g) (o : V)
    (c : V → V → ℝ) (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (h : AtomPricing g r (fun e => if e ∈ star g r then 0 else c (g e).1 (g e).2) b) :
    ∃ l, IsTour o l ∧
      pathCost c o l o + (2*b + ∑ e ∈ star g r, c (g e).1 (g e).2) / 6 ≤
        4/3 * objective c (graphPoint 4 g) ∧
      pathCost c o l o ≤ 4/3 * objective c (graphPoint 4 g) := by
  obtain ⟨hb,ha⟩ := h.charged
  obtain ⟨X,F,he,hc,hw⟩ := ChargedWalks.cost (w := fun e => c (g e).1 (g e).2) hg ha
  obtain ⟨l,ht,hl⟩ := parity_completion_tour o he hc
  have hn : 0 ≤ ∑ e ∈ star g r, c (g e).1 (g e).2 := by
    refine sum_nonneg fun e _ => ?_
    have hf := ct (g e).1 (g e).2 (g e).1
    rw [cz,cs (g e).2 (g e).1] at hf
    linarith
  refine ⟨l,ht,?_⟩
  rw [graphPoint_cost 4 g c cs]
  push_cast
  constructor <;> linarith only [hw,hl c cs cz ct,hb,hn]

#print axioms AtomPricing.tour

end
end RailBridge.Paired
