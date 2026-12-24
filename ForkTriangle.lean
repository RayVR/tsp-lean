import ForkSwitch

/-!
# The price of a triangle away from the root

Connect the two arms of the triangle. The new edge has a parallel mate.
A change of both colors puts the removed vertex in the selected split
in every row. The two other vertices need only two upper bounds.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {w : E → ℝ} {C : V → (E → Bool) → ℝ}
    {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- The price bound uses all three vertex terms on the triangle. At v the
two triangle edges have one color. The other two have the opposite color. -/
theorem Arms.triangle_gap (h : Arms g v p a) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (u : Rest v) (hfirst : ∀ j, a j = u → j = 0)
    (hsmall : RootedPrices (smooth g a) u)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ t, StarPrice (star g t) (C t))
    (hu : C u.val = fun _ => 0) (hf : ¬ PriceReply g u.val w C)
    {d : E} (hd : g d = ((a 2).val,(a 3).val) ∨ g d = ((a 3).val,(a 2).val))
    {A B : ℝ} (hc : ∀ x, Parity g x → x (p 0) = x (p 1) → x (p 2) = x (p 3) →
      x (p 0) ≠ x (p 2) → C v x + C (a 2).val x + C (a 3).val x ≤
        if x (p 2) = x d then A else B) :
    3 * (spare a u (w ∘ p) + |max (w (p 2)) (w (p 3)) - w d|) < A + 2*B := by
  obtain ⟨r,hr,hi⟩ := number_star _ (hg.degree u.val)
  obtain ⟨s,hb⟩ := test_of_failure hg hC hr hi hf
  obtain ⟨z,_,hz⟩ := (hC v).read h.distinct h.image
  let G := smooth g a
  let c := carry g v p C
  let W := jointCost g a u w p
  let q : Keep g v := ⟨d,by rcases hd with hd|hd <;> simp [hd,(a 2).property,(a 3).property]⟩
  have hq : G (.inr q) = (a 2,a 3) ∨ G (.inr q) = (a 3,a 2) := by
    rcases hd with hd|hd
    · left
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hd)) (Subtype.ext (congrArg Prod.snd hd))
    right
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hd)) (Subtype.ext (congrArg Prod.snd hd))
  have hlocal (y) (hy : Parity G y) (he : y (.inl false) ≠ y (.inl true)) :
      c (a 2) y + c (a 3) y ≤ if y (.inl true) = y (.inr q) then A - z 1 else B - z 1 := by
    have hx := h.parity hl hy
    have hx' : C v (y ∘ collapse g v p) = z 1 := by
      rw [hz _ (hx v),h.state,if_neg he]
    have hprice := hc _ hx (by simp [h.at_arm]) (by simp [h.at_arm]) (by simpa [h.at_arm])
    rw [hx',Function.comp_apply,h.at_arm,Function.comp_apply,
      show collapse g v p d = .inr q from collapse_keep p q] at hprice
    change z 1 + c (a 2) y + c (a 3) y ≤
      (if y (.inl true) = y (.inr q) then A else B) at hprice
    split_ifs at hprice ⊢ <;> linarith
  obtain ⟨hi',ht,hstar,hzero⟩ := h.test_data hl u hr hi hC hu
  obtain ⟨i,x,H,htest,hdiff,hcost⟩ := hsmall.parallel_test (h.quartic hl hg h6)
    (joint_nonneg a u p hw) hstar hzero
    (fun he => absurd (hfirst 2 he) (by decide)) (fun he => absurd (hfirst 3 he) (by decide))
    (h.simple.ne (by decide)) (f := .inl true) rfl hq (by simp) (e := .inl false)
    (by simp) (by simp) hlocal hi' ht s
  let t := (z 0 + 6 * leastArm a u (w ∘ p) - z 1) / 6
  have hgap := h.test_gap hl u hfirst hb hw hz htest t (z 1) le_rfl (by unfold t; linarith)
  have hbad (j) : ¬ SameColorConnected g p a u w t (x j) := fun ha => hdiff j ha.1
  simp only [hbad,if_false,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at hgap
  change (∑ j, rowExcess W c (x j) (H j)) ≤ A - z 1 + 2 * (B - z 1) -
    3 * |max (w (p 2)) (w (p 3)) - w d| at hcost
  change 0 < (∑ j, rowExcess W c (x j) (H j)) + 3 * (z 1 - spare a u (w ∘ p)) at hgap
  linarith only [hgap,hcost]

#print axioms Arms.triangle_gap

/-- In any first failure this strict inequality holds at each corner of
every triangle disjoint from the root. The number l bounds the prices of
the other interior edges at the chosen corner from below. -/
theorem triangle_of_failure {n : ℕ} (ih : AtomicPrices n)
    (h4 : 4 ≤ Fintype.card V) (hn : Fintype.card V ≤ n + 1)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    {u : V} (hw : ∀ d, 0 ≤ w d) (hC : ∀ t, StarPrice (star g t) (C t))
    (hu : C u = fun _ => 0) (hf : ¬ PriceReply g u w C)
    (v b c : V) (hv : v ≠ u) (hb : b ≠ u) (hc : c ≠ u)
    (hvb : v ≠ b) (hvc : v ≠ c) (hbc : b ≠ c)
    (d e f : E) (hd : d ∈ star g v ∩ star g b) (he : e ∈ star g v ∩ star g c)
    (hfd : f ∈ star g b ∩ star g c)
    (l : ℝ) (hl' : ∀ i ∈ star g v, i ≠ d → i ≠ e → i ∉ star g u → l ≤ w i) (m : ℝ) :
    ∃ x, Parity g x ∧ x d = x e ∧ (∃ i ∈ star g v, x i ≠ x d) ∧
      l + min (w d) (w e) + |max (w d) (w e) - w f| + m * (2 - 3 * diff (x d) (x f)) <
        C v x + C b x + C c x := by
  have hde : d ≠ e := by
    intro h
    rw [← h] at he
    rcases star_inter_ends hvb hd with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      rcases star_inter_ends hvc he with ⟨h3,h4'⟩|⟨h3,h4'⟩
    · exact hbc (h2.symm.trans h4')
    · exact hvc (h1.symm.trans h3)
    · exact hvb (h3.symm.trans h1)
    · exact hbc (h1.symm.trans h3)
  obtain ⟨q,hq,hq',hq0,hq1⟩ := order_marks _ (hg.degree v)
    (mem_inter.mp hd).1 (mem_inter.mp he).1 hde
  let π : Fin 4 → Fin 4 := if q 2 ∈ star g u then ![2,3,0,1] else ![3,2,0,1]
  have hinj : Function.Injective π := by unfold π; split <;> decide
  let p := q ∘ π
  have hi : univ.image p = star g v := by
    rw [show p = q ∘ π from rfl,← image_image,
      image_univ_of_surjective (Finite.surjective_of_injective hinj),hq']
  obtain ⟨a,h⟩ := arms_of_simple (h6.simple hg h4) (hq.comp hinj) hi
  have hp2 : p 2 = d := by unfold p π; split <;> exact hq0
  have hp3 : p 3 = e := by unfold p π; split <;> exact hq1
  let t : Rest v := ⟨u, hv.symm⟩
  have ha2 : (a 2).val = b := congrArg Subtype.val ((h.incident 2 ⟨b,hvb.symm⟩).mp
    (by rw [show (q ∘ π) 2 = d from hp2]; exact (mem_inter.mp hd).2))
  have ha3 : (a 3).val = c := congrArg Subtype.val ((h.incident 3 ⟨c,hvc.symm⟩).mp
    (by rw [show (q ∘ π) 3 = e from hp3]; exact (mem_inter.mp he).2))
  have hm (i) : p i ∈ star g v := hi ▸ mem_image_of_mem p (mem_univ i)
  have h1 : p 1 ∉ star g u := by
    by_cases h2 : q 2 ∈ star g u
    · have h0 : p 0 ∈ star g u := by simp [p,π,h2]
      intro h1
      exact h.distinct.ne (by decide : (0 : Fin 4) ≠ 1) (card_le_one.mp
        (h6.simple hg h4 v u hv) _ (mem_inter.mpr ⟨hm 0,h0⟩) _ (mem_inter.mpr ⟨hm 1,h1⟩))
    simp [p,π,h2]
  have hfirst (i) (hh : a i = t) : i = 0 := by
    fin_cases i
    · rfl
    · exact (h1 ((h.incident 1 t).mpr hh)).elim
    · exact (hb (ha2.symm.trans (congrArg Subtype.val hh))).elim
    · exact (hc (ha3.symm.trans (congrArg Subtype.val hh))).elim
  have hprice (i : Fin 4) (hi : i ≠ 2) (hj : i ≠ 3) (hk : p i ∉ star g u) : l ≤ w (p i) :=
    hl' _ (hm i) (hp2 ▸ h.distinct.ne hi) (hp3 ▸ h.distinct.ne hj) hk
  have hlow : l + min (w d) (w e) ≤ spare a t (w ∘ p) := by
    simp only [spare,Function.comp_apply,hp2,hp3]
    have hle := hprice 1 (by decide) (by decide) h1
    apply add_le_add_right
    split
    · exact hle.trans (le_add_of_nonneg_left (hw _))
    next h0 =>
      exact le_min (hprice 0 (by decide) (by decide) (fun he => h0 ((h.incident 0 t).mp he))) hle
  have hp : g f = ((a 2).val,(a 3).val) ∨ g f = ((a 3).val,(a 2).val) := by
    rw [ha2,ha3]
    rcases star_inter_ends hbc hfd with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    exact Or.inr (Prod.ext h1 h2)
  let M := l + min (w d) (w e) + |max (w d) (w e) - w f|
  by_contra hno
  have hg' : Arms g v p a := h
  have hgap := hg'.triangle_gap hg hl h6 t hfirst (h.smaller_prices ih h4 hn hg hl h6 t)
    hw hC hu hf hp (A := M + 2*m) (B := M - m) (by
      intro x hx _ h23 h02
      rw [hp2,hp3] at h23
      rw [hp2] at h02
      rw [ha2,ha3,hp2]
      have hle : C v x + C b x + C c x ≤ M + m * (2 - 3 * diff (x d) (x f)) :=
        le_of_not_gt fun h' => hno ⟨x,hx,h23,⟨p 0,hm 0,h02⟩,h'⟩
      unfold diff at hle
      split_ifs at hle ⊢ <;> linarith only [hle])
  rw [hp2,hp3] at hgap
  unfold M at hgap
  linarith only [hgap,hlow]

#print axioms triangle_of_failure
end
end RailBridge.Paired
