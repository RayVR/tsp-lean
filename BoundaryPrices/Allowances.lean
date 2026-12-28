import BoundaryPrices.TerminalCuts

/-!
# A sufficient condition on three residual cut capacities

One split uses its own allowance. A conflict that contains
different splits can use half the sum of the three allowances.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

variable [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} {cap : E → ℝ}

omit [DecidableEq E] in
theorem route_of_two {K : Type} {L : X → K → Prop} {H : Y → K → Prop}
    {R : X → Y → Prop} {P : X → E → Prop} {Q : Y → E → Prop}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hc : ∀ e, 0 ≤ cap e)
    (hl : ∀ i k t, L i k → L i t → k = t)
    (hr : ∀ j k t, H j k → H j t → k ≠ t → ∀ a, H j a)
    (hv : ∀ i j, R i j ↔ Join.Compatible L H i j)
    (hs : ∀ (D : Finset E) i j k, L i k → H j k → (∀ e, P i e → Q j e → e ∈ D) →
      (∑ i ∈ univ.filter (fun i => L i k), p i) +
      (∑ j ∈ univ.filter (fun j => H j k), q j) ≤ (∑ j, q j) + ∑ e ∈ D, cap e)
    (hm : ∀ (D : Finset E) i a j k t, L i k → L a t → k ≠ t →
      (∀ e, P i e → Q j e → e ∈ D) → (∀ e, P a e → Q j e → e ∈ D) →
      (∑ i ∈ univ.filter (splitTest L none), p i) +
      (∑ j ∈ univ.filter (banTest H none), q j) ≤ (∑ j, q j) + ∑ e ∈ D, cap e) :
    Routed p q R (fun i j e => P i e ∧ Q j e) cap := by
  apply (route_iff_rectangles (A := P) (B := Q) he).mpr
  intro I J D hf hd
  have hpos : 0 ≤ ∑ e ∈ D, cap e := sum_nonneg fun e _ => hc e
  rcases I.eq_empty_or_nonempty with hI|⟨i,hi⟩
  · rw [hI,sum_empty]
    exact add_nonneg (sum_nonneg fun j _ => hq j) hpos
  rcases Jᶜ.eq_empty_or_nonempty with hJ|⟨j,hj⟩
  · have hs' := sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => hp i
    rw [(compl_eq_empty_iff J).mp hJ,← he]
    exact hs'.trans (le_add_of_nonneg_right hpos)
  have hall (a) (ha : a ∈ I) : ∃ k, L a k := by
    have hn := mt (hv a j).mpr (hf a ha j (mem_compl.mp hj))
    unfold Join.Compatible at hn
    push_neg at hn
    exact ⟨_,hn.choose_spec.1⟩
  have ban (a) (ha : a ∈ I) (k) (hk : L a k) (b) (hb : b ∈ Jᶜ) : H b k := by
    have hn := mt (hv a b).mpr (hf a ha b (mem_compl.mp hb))
    unfold Join.Compatible at hn
    push_neg at hn
    obtain ⟨t,ht,ht'⟩ := hn
    rwa [hl a k t hk ht]
  have sub (a) (ha : a ∈ I) := hd a ha j (mem_compl.mp hj)
  have bound (s : X → Prop) (t : Y → Prop) (hi' : ∀ a ∈ I, s a) (hj' : ∀ b ∈ Jᶜ, t b)
      (h : (∑ a ∈ univ.filter s, p a) + (∑ b ∈ univ.filter t, q b) ≤
        (∑ b, q b) + ∑ e ∈ D, cap e) :
      (∑ a ∈ I, p a) ≤ (∑ b ∈ J, q b) + ∑ e ∈ D, cap e := by
    have h₁ : I ⊆ univ.filter s := fun a ha => mem_filter.mpr ⟨mem_univ _,hi' a ha⟩
    have h₂ : Jᶜ ⊆ univ.filter t := fun b hb => mem_filter.mpr ⟨mem_univ _,hj' b hb⟩
    have hle := (add_le_add
      (sum_le_sum_of_subset_of_nonneg h₁ (fun a _ _ => hp a))
      (sum_le_sum_of_subset_of_nonneg h₂ (fun b _ _ => hq b))).trans h
    linarith only [hle,sum_add_sum_compl J q]
  obtain ⟨k,hk⟩ := hall i hi
  by_cases h : ∀ a ∈ I, L a k
  · exact bound _ _ h (ban i hi k hk) (hs D i j k hk (ban i hi k hk j hj) (sub i hi))
  push_neg at h
  obtain ⟨a,ha,hn⟩ := h
  obtain ⟨t,ht⟩ := hall a ha
  have hne : k ≠ t := fun h => hn (h.symm ▸ ht)
  exact bound (splitTest L none) (banTest H none) (fun a ha => hall a ha)
    (fun b hb => hr b k t (ban i hi k hk b hb) (ban a ha t ht b hb) hne)
    (hm D i a j k t hk ht hne (sub i hi) (sub a ha))

/-- Each terminal cut uses the capacity left after the initial repairs.
No condition on the color of the root is necessary. -/
theorem residual_cuts (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hc : ∀ e, 0 ≤ cap e) {r : ↥((A.erase o).powersetCard 2) → ℝ}
    (hcut : ∀ B ⊆ S, ∀ k : ↥((A.erase o).powersetCard 2), A ∩ border g B = k.val →
      r k ≤ ∑ e ∈ across g S B, cap e)
    (hs : ∀ k, (∑ i ∈ univ.filter (fun i => splitAt g u S b A o f i k), p i) +
      (∑ j ∈ univ.filter (fun j => splitAt g u Sᶜ b A o h j k), q j) ≤
        (∑ j, q j) + r k)
    (hm : (∑ i ∈ univ.filter (fun i => splitTest (splitAt g u S b A o f) none i), p i) +
      (∑ j ∈ univ.filter (fun j => banTest (splitAt g u Sᶜ b A o h) none j), q j) ≤
        (∑ j, q j) + (∑ k, r k)/2) :
    Routed p q (fun i j => Valid g u (glue g S (f i) (h j)))
      (fun i j e => e ∈ inside g S ∧ Valid g u ((glue g S (f i) (h j)).addEdges {e})) cap := by
  have h := route_of_two (P := permits g u S b A o f (inside g S)) (Q := fun _ _ => True)
    hp hq he hc
    (split_unique hu ha h4 ho hl) (split_all h4 ho) (six_split_iff hu hd ha h4 ho hl hr)
  have hP (e) (hi : e ∈ inside g S) : e ∉ border g S :=
    fun h => mem_border.mp h (iff_of_true (mem_inside.mp hi).1 (mem_inside.mp hi).2)
  refine Routed.change (h ?_ ?_) ?_
  · intro D i _ k hk _ hi
    obtain ⟨B,hb,ht,hB,_⟩ := split_cut hu hd ha h4 ho hl hk (fun e h => hi e h trivial)
    exact (hs k).trans (add_le_add_left ((hcut B hb k ht).trans
      (sum_le_sum_of_subset_of_nonneg hB (fun e _ _ => hc e))) _)
  · intro D i a _ k t hk ht hne hi ha'
    obtain ⟨B,hb,hk',hB,_⟩ := split_cut hu hd ha h4 ho hl hk (fun e h => hi e h trivial)
    obtain ⟨C,hc',ht',hC,_⟩ := split_cut hu hd ha h4 ho hl ht (fun e h => ha' e h trivial)
    have hle := two_splits h4 ho hne hb hc' hk' ht' hB hC hc hcut
    exact hm.trans (add_le_add_left ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (hle.trans_eq (mul_comm _ _))) _)
  · intro i j e hi
    refine Or.inr ⟨hi.1.1,repair_of_permits hu hd ha h4 ho hl hr hP i j hi.1 ⟨hi.1.1,?_⟩⟩
    intro he'
    exact (mem_compl.mp (mem_inside.mp he').1 (mem_inside.mp hi.1.1).1).elim

#print axioms residual_cuts

end
end RailBridge.ShorePrice
