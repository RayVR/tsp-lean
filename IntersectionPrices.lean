import RootIntersection
import PriceRays
import PriceAtoms

/-!
# A common repair and a prescribed comparison at one endpoint

A single color comparison can exclude every positive state price at a vertex.
The count of even intersections permits that comparison at either end of a chosen edge.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {g : E → Option V × Option V}

omit [Fintype E] in
private theorem avoid_price {S : Finset E} {C : (E → Bool) → ℝ} (hC : StarPrice S C) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∃ s : Bool, ∀ x : E → Bool,
      Even (∑ i ∈ S, (x i).toNat) → (x a ^^ x b) = s → C x ≤ 0 := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,_,α,β,hα,hβ,_,h⟩ := hC.pair_charge
  have he (x : E → Bool) (hx : Even (∑ i ∈ S, (x i).toNat)) :
      C x ≤ α * (2 - 3 * diff (x a) (x b)) + β * (3 * diff (x a) (x c) - 2) := by
    simpa [sep,rate] using h (fun _ : Unit => 1) (fun _ => x) (by simp) (by simp) (fun _ => hx)
  rcases le_total β α with hle | hle
  · refine ⟨a,b,ha,hb,hab,true,?_⟩
    intro x hx hs
    have hn : x a ≠ x b := by intro h'; simp [h'] at hs
    apply (he x hx).trans
    simp only [diff,if_neg hn]
    split <;> linarith
  refine ⟨a,c,ha,hc,hac,false,?_⟩
  intro x hx hs
  have hq : x a = x c := (by decide : ∀ i j : Bool, (i ^^ j) = false → i = j) _ _ hs
  apply (he x hx).trans
  simp only [diff,if_pos hq]
  split <;> linarith

/-- Pay for the repair edge and the other state prices.
One endpoint has no price limit. The reply has zero root price. -/
theorem intersection_reply (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2)
    {e : E} (he : e ∉ star g none) {v : V} (hev : e ∈ star g (some v))
    {w : E → ℝ} {C : Option V → (E → Bool) → ℝ} (hC : StarPrice (star g (some v)) (C (some v)))
    (hc : ∀ x, Parity g x → 6 * w e + ∑ i ∈ univ.erase (some v), C i x ≤ ∑ d, w d) :
    PriceReply g none w C := by
  obtain ⟨a,b,ha,hb,hab,s,hs⟩ := avoid_price hC
  refine ⟨_,StarPrice.zero (hg.degree _),?_⟩
  intro y hy
  obtain ⟨z,hz,hy',hs',h⟩ := one_repair_prescribed hsize hg hl hr he hev ha hb hab s hy
  refine ⟨z,{e},hz,hy',h,?_⟩
  rw [sum_singleton,← sum_erase_add _ (fun i => C i z) (mem_univ (some v))]
  linarith only [hc z hz,hs z (hz _) hs']

private theorem cheap_interior (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    ∃ e, e ∉ star g none ∧ (∃ v : V, e ∈ star g (some v)) ∧
      (2 * (Fintype.card V - 1 : ℕ) : ℝ) * w e ≤ ∑ d, w d := by
  let D := univ \ star g none
  have hcard : D.card = 2 * (Fintype.card V - 1) := interior_card hg hl
  obtain ⟨e,he,hm⟩ := exists_min_image D w (card_pos.mp (by omega))
  have hn := (mem_sdiff.mp he).2
  refine ⟨e,hn,?_,?_⟩
  · have hd := hl e
    rcases hz : g e with ⟨_|v,_|u⟩ <;> simp [star,hz] at hn hd
    exact ⟨v,by simp [star,hz,Ne.symm hd]⟩
  have hi := (sum_le_sum hm).trans (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (fun d _ _ => hw d))
  simpa [sum_const,hcard,nsmul_eq_mul] using hi

/-- Arbitrary nonnegative edge prices suffice when every state price is zero. -/
theorem intersection_zero_reply (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) : PriceReply g none w (fun _ _ => 0) := by
  obtain ⟨e,he,⟨v,hv⟩,hc⟩ := cheap_interior hsize hg hl hw
  apply intersection_reply hsize hg hl hr he hv (StarPrice.zero (hg.degree _))
  intro x _
  rw [sum_const_zero,add_zero]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hw e)) hc
  exact_mod_cast (show 6 ≤ 2 * (Fintype.card V - 1) by omega)

open FractionalCuts TSPRealTours in
/-- One distribution suffices for all symmetric metrics.
On n vertices the factor is 1 + 1/(n−2) against the half-edge point. -/
theorem intersection_tours (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2) (r : Option V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List (Option V)),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : Option V → Option V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (1 + 1 / (Fintype.card V - 1 : ℕ)) * objective c (graphPoint 4 g) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let h : ℝ := (Fintype.card V - 1 : ℕ)
  have hh : 0 < h := by unfold h; exact_mod_cast (show 0 < Fintype.card V - 1 by omega)
  have hp (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
      ∃ T F, EvenState g T ∧ Connected g (T ∪ F) ∧ Connected g (Tᶜ ∪ F) ∧
        (∑ d ∈ F, w d) ≤ ∑ d, (1 / (2*h)) * w d := by
    obtain ⟨e,he,⟨v,hv⟩,hc⟩ := cheap_interior hsize hg hl hw
    obtain ⟨p,hi,hp⟩ := number_star _ (hg.degree none)
    let y := Function.extend p (pattern 1) (fun _ => false)
    have eq : y ∘ p = pattern 1 := funext fun j => hi.extend_apply (pattern 1) (fun _ => false) j
    have hy : Even (∑ d ∈ star g none, (y d).toNat) := by
      rw [← hp,sum_image hi.injOn]
      change Even (∑ j, ((y ∘ p) j).toNat)
      rw [eq]
      exact pattern_even _
    obtain ⟨a,ha,ha'⟩ := number_star _ (hg.degree (some v))
    have hm (i) : a i ∈ star g (some v) := ha' ▸ mem_image_of_mem a (mem_univ i)
    obtain ⟨z,hz,hy',_,hconn⟩ := one_repair_prescribed hsize hg hl hr he hv
      (hm 0) (hm 1) (ha.ne (by decide)) true hy
    have con (b : Bool) : Connected g (color z b ∪ {e}) := by
      obtain ⟨j,hj⟩ := (by decide : ∀ b, ∃ j, pattern 1 j = b) b
      have hm : p j ∈ star g none := hp ▸ mem_image_of_mem p (mem_univ j)
      have hd : p j ∈ color z b := mem_filter.mpr ⟨mem_univ _,(hy' _ hm).trans ((congrFun eq j).trans hj)⟩
      have hsub : ({e} : Finset E) \ star g none = {e} := by
        ext d
        by_cases hd : d = e <;> simp [hd,he]
      simpa only [hsub] using attach_star (hconn b) hm hd
    have heq : (color z true)ᶜ = color z false := by ext; simp [color]
    refine ⟨color z true,{e},even_color hz hg true,con _,by rw [heq]; exact con _,?_⟩
    rw [sum_singleton,← mul_sum,one_div,le_inv_mul_iff₀ (by positivity : 0 < 2 * h)]
    exact hc
  have hall : Connected g univ := by
    obtain ⟨_,_,_,hc,_,_⟩ := hp (fun _ => 0) (fun _ => le_rfl)
    exact connected_mono hc (subset_univ _)
  have he : EvenState g univ := by
    simpa [color] using even_color (g := g) (x := fun _ => false) (fun _ => by simp) hg false
  obtain ⟨A,_,q,l,hq,ht,htour,hcost⟩ := complementary_tours r (b := fun _ => 1 / (2*h)) hall he hp
  refine ⟨A,_,q,l,hq,ht,htour,?_⟩
  intro c cs cz cn ct
  refine (hcost c cs cz cn ct).trans_eq ?_
  rw [graphPoint_cost 4 g c cs,← mul_sum]
  change _ = (1 + 1/h) * _
  push_cast
  ring

#print axioms intersection_reply
#print axioms intersection_zero_reply
#print axioms intersection_tours

end
end RailBridge.Paired
