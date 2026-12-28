import TourAmplification.Tours
import TourAmplification.Crossings

/-!
# Reflection across two links

The two open walks on one side can use different ports even when
the cheapest open walk prefers one of them. The last walk can be
closed or have the two ports as its ends.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


variable {U V E F : Type} [Fintype E] [Fintype F]
    {g : E → U × U} {h : F → V × V} {s : U} {t : V}
    {a : Bool → U} {b : Bool → V}
    {x w : E → ℝ} {y z : F → ℝ} {d : ℕ} {L R : ℝ}

theorem price_nonneg (hw : ∀ e, 0 ≤ w e) (m : E → ℕ) : 0 ≤ price w m :=
  sum_nonneg fun e _ => mul_nonneg (hw e) (Nat.cast_nonneg _)

/-- Bound the closed cost plus twice the open cost at all nonnegative
link prices. The internal costs and their allowance stay fixed. -/
def LinkBound (g : E → U × U) (h : F → V × V) (w : E → ℝ) (z : F → ℝ)
    (s : U) (t : V) (a : Bool → U) (b : Bool → V) (T : ℝ) : Prop :=
  ∀ c : Bool → ℝ, (∀ i, 0 ≤ c i) →
    ∃ m n, Spans (stitch g h a b) m ∧
      Ends (stitch g h a b) m (.inl s) (.inr t) 0 ∧
      Spans (stitch g h a b) n ∧ Ends (stitch g h a b) n (.inl s) (.inr t) 1 ∧
      price (patch w z c) m + 2 * price (patch w z c) n ≤ T + 2 * (c false + c true)

theorem Joint.link_bound [Fintype U] [Fintype V] (hj : Joint d) (hd : Even d)
    (hl : Side d g x w s a L) (hr : Side d h y z t b R) :
    LinkBound g h w z s t a b (4 * (L + R)) := by
  intro c hc
  obtain ⟨m,n,hmc,hme,hnc,hne,h⟩ := hj _ _ _ _ _ (.inl s) (.inr t) _
    (hl.stitch_data hr hd hc) (by simp) (hl.stitch_cuts hr)
  exact ⟨m,n,hmc,hme,hnc,hne,by linarith only [h]⟩

variable {T : ℝ}

/-- A sufficiently large common price imposes minimum use of the cut.
The new graph needs only one copy of each side. -/
theorem LinkBound.minimum (hj : LinkBound g h w z s t a b T)
    (hl : ∀ e, 0 ≤ w e) (hr : ∀ e, 0 ≤ z e) (ht : 0 ≤ T)
    (c : Bool → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ m n, Spans (stitch g h a b) m ∧
      Ends (stitch g h a b) m (.inl s) (.inr t) 0 ∧
      Spans (stitch g h a b) n ∧ Ends (stitch g h a b) n (.inl s) (.inr t) 1 ∧
      links m false + links m true = 2 ∧ links n false + links n true = 1 ∧
      price (patch w z c) m + 2 * price (patch w z c) n ≤
        T + 2 * (c false + c true) := by
  let C := T + 2 * (c false + c true) + 1
  have hc' : ∀ i, 0 ≤ c i + C := by
    intro i
    unfold C
    linarith [hc i,hc false,hc true]
  obtain ⟨m,n,hmc,hme,hnc,hne,hw⟩ := hj _ hc'
  have H (l : E ⊕ F ⊕ Bool → ℕ) :
      price (patch w z (fun i => c i + C)) l =
        price (patch w z c) l + C * ↑(links l false + links l true) := by
    rw [stitch_price,stitch_price,Nat.cast_add]
    ring
  rw [H,H] at hw
  obtain ⟨hm,hm'⟩ := stitch_count hmc hme
  obtain ⟨hn,hn'⟩ := stitch_count hnc hne
  have hc'' : ∀ e, 0 ≤ patch w z c e := by
    rintro (e|e|i)
    · exact hl e
    · exact hr e
    · exact hc i
  have hs : links m false + links m true = 2 ∧ links n false + links n true = 1 := by
    by_contra he
    have hf : 5 ≤ (↑(links m false + links m true : ℕ) : ℝ) +
        2 * ↑(links n false + links n true : ℕ) := by
      exact_mod_cast (show 5 ≤ links m false + links m true +
        2 * (links n false + links n true) by omega)
    have hp : 0 ≤ C := by unfold C; linarith [hc false,hc true]
    have heq : T + 2 * (c false + C + (c true + C)) < 5 * C := by
      unfold C
      linarith
    have hh := mul_le_mul_of_nonneg_left hf hp
    rw [mul_add,mul_left_comm C (2 : ℝ),mul_comm C (5 : ℝ)] at hh
    apply (not_le_of_gt heq)
    exact hh.trans ((add_le_add (le_add_of_nonneg_left (price_nonneg hc'' m))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (price_nonneg hc'' n))
        (by norm_num : (0 : ℝ) ≤ 2))).trans hw)
  rw [hs.1,hs.2,Nat.cast_one,Nat.cast_ofNat] at hw
  exact ⟨m,n,hmc,hme,hnc,hne,hs.1,hs.2,by linarith only [hw]⟩

theorem PortCuts.closed {l : E → ℕ} {m : Bool → ℕ}
    (hc : PortCuts g l a s 0 m) (hm : m false + m true = 2) :
    Spans g l ∧ Ends g l (a false) (a true) (m true % 2) := by
  by_cases ht : m true = 1
  · rw [ht]
    exact hc.different ht
  obtain ⟨i,hi⟩ : ∃ i : Bool, m (!i) = 0 := by
    by_cases h : m true = 0
    · exact ⟨false,h⟩
    exact ⟨true,show m false = 0 by omega⟩
  obtain ⟨hg,he⟩ := hc.same i hi
  refine ⟨hg,fun f => ?_⟩
  have hf := he f
  split <;> split at hf <;> omega

theorem PortCuts.opened {l : E → ℕ} {m : Bool → ℕ}
    (hc : PortCuts g l a s 1 m) (hm : m false + m true = 1) :
    Spans g l ∧ Ends g l s (a (decide (m true = 1))) 1 := by
  apply hc.same
  by_cases ht : m true = 1 <;> simp [ht] <;> omega

private theorem reverse_side (h : Side d g x w s a L) :
    Side d g x w s (fun i => a (!i)) L := by
  refine ⟨h.distinct,h.pos,h.cost,h.scale,?_,h.value,?_⟩
  · intro f
    simpa [eq_comm (a := f (a true)) (b := f (a false))] using h.parity f
  intro f hf
  have he := h.cuts f hf
  by_cases hh : f (a true) = f (a false)
  · simpa [hh] using he
  simpa [hh,Ne.symm hh] using he

/-- A single side can send the two open walks to different ports.
The other walk either closes or runs from port to port. -/
theorem Joint.mirror [Fintype U] (hj : Joint d) (hd : Even d) (hl : Side d g x w s a L) :
    ∃ k m n : E → ℕ, Spans g k ∧
      (Ends g k (a false) (a true) 0 ∨ Ends g k (a false) (a true) 1) ∧
      Spans g m ∧ Ends g m s (a false) 1 ∧ Spans g n ∧ Ends g n s (a true) 1 ∧
      price w k + price w m + price w n ≤ 4 * L := by
  have hL : 0 ≤ L := hl.value ▸ sum_nonneg fun e _ => mul_nonneg (hl.pos e) (hl.cost e)
  obtain ⟨p,q,hpc,hpe,hqc,hqe,hp,hq,h⟩ :=
    (hj.link_bound hd hl (reverse_side hl)).minimum hl.cost hl.cost (by linarith)
      (fun _ => 0) (fun _ => le_rfl)
  simp only [stitch_price,zero_mul,add_zero] at h
  obtain ⟨pl,pr⟩ := stitch_ports hpc hpe
  obtain ⟨ql,qr⟩ := stitch_ports hqc hqe
  obtain ⟨k,hk,he,hk'⟩ : ∃ k, Spans g k ∧ Ends g k (a false) (a true) (links p true % 2) ∧
      2 * price w k ≤ price w (p ∘ Sum.inl) + price w (fun e => p (.inr (.inl e))) := by
    rcases le_total (price w (p ∘ Sum.inl)) (price w (fun e => p (.inr (.inl e)))) with hle|hle
    · exact ⟨_,(pl.closed hp).1,(pl.closed hp).2,by linarith only [hle]⟩
    refine ⟨_,(pr.closed hp).1,fun f => ?_,by linarith only [hle]⟩
    simpa only [Bool.not_false,Bool.not_true,eq_comm (a := f (a true)) (b := f (a false))]
      using (pr.closed hp).2 f
  have hor : Ends g k (a false) (a true) 0 ∨ Ends g k (a false) (a true) 1 := by
    rcases (show links p true % 2 = 0 ∨ links p true % 2 = 1 by omega) with ht|ht
    · exact Or.inl (ht ▸ he)
    exact Or.inr (ht ▸ he)
  obtain ⟨hlc,hlo⟩ := ql.opened hq
  obtain ⟨hrc,hro⟩ := qr.opened hq
  cases hbit : decide (links q true = 1) <;> rw [hbit] at hlo hro
  · exact ⟨_,_,_,hk,hor,hlc,hlo,hrc,hro,by linarith only [h,hk']⟩
  exact ⟨_,_,_,hk,hor,hrc,hro,hlc,hlo,by linarith only [h,hk']⟩

#print axioms LinkBound.minimum
#print axioms Joint.mirror

end
end TourAmplification
