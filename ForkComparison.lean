import ForkRates
import ForkTriples

/-!
# One comparison in a root test

A list of rows only needs the total number of differences. The price
can select the repeated root split after the comparison charge.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

/-- Use the actual difference bit when the split counts permit it.
Otherwise the split indicator selects an ordinary test triple. -/
private theorem select_test {q : ℕ} (hq : 0 < q) (s : Fin 4)
    (k : Fin (3*q) → Fin 4) (D : Fin (3*q) → Bool) (cost : Fin (3*q) → ℝ)
    (hn : let n : Fin 4 → ℕ := fun a => ∑ i, if k i = a then 1 else 0
          (s = 0 → n 1 = q ∧ n 2 = q ∧ n 3 = q) ∧
          (s ≠ 0 → n 0 = q ∧ n s = 0))
    {P : Prop} (hd : (∑ i, (D i).toNat) = 2*q)
    (hh : P → s ≠ 0 → ∀ a, a ≠ 0 →
      (∑ i, if k i = a ∧ D i = false then 1 else 0 : ℕ) ≤
       ∑ i, if k i = a ∧ D i = true then 1 else 0) :
    ∃ j, ∃ t : Fin 3 → Fin (3*q), allowedSplit s j ∧ (∀ i, k (t i) = testState s j i) ∧
      (s = 0 ∨ P → (∑ i, (D (t i)).toNat) = 2) ∧ q * (∑ i, cost (t i)) ≤ ∑ i, cost i := by
  classical
  let d := if s = 0 ∨ P then D else fun i => decide (k i ≠ 0)
  have hd' : (∑ i, (d i).toNat) = 2*q := by
    by_cases h : s = 0 ∨ P
    · simpa [d,h] using hd
    have hc : (∑ i, (d i).toNat) + (∑ i, if k i = 0 then 1 else 0) = 3*q := by
      rw [← sum_add_distrib]
      conv => rhs; rw [show 3*q = ∑ _ : Fin (3*q), 1 by simp]
      exact sum_congr rfl fun i _ => by by_cases he : k i = 0 <;> simp [d,h,he]
    have h0 : (∑ i, if k i = 0 then 1 else 0 : ℕ) = q := (hn.2 (not_or.mp h).1).1
    rw [h0] at hc
    omega
  let f i := 3 * (q : ℝ) * cost i - ∑ j, cost j
  have hf : (∑ i, f i) ≤ 0 := by
    simp only [f,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,sub_self,le_refl]
  obtain ⟨j,t,hj,ht,hcount,hc⟩ := select_two hq s k d f hn hd' (by
    intro hs a ha
    by_cases h : s = 0 ∨ P
    · rw [show d = D from if_pos h]
      exact hh (h.resolve_left hs) hs a ha
    exact sum_le_sum fun i _ => by by_cases he : k i = a <;> simp [d,h,he,ha]) hf
  refine ⟨j,t,hj,ht,fun h => ?_,?_⟩
  · rwa [show d = D from if_pos h] at hcount
  simp only [f,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at hc
  linarith only [hc]

variable {E : Type} [DecidableEq E] {q : ℕ}

omit [DecidableEq E] in
private theorem sep_count (x : Fin (3*q) → E → Bool) (d e : E) :
    (∑ i, diff (x i d) (x i e)) =
      ((∑ i, if x i d = x i e then 0 else 1 : ℕ) : ℝ) := by
  simp only [diff,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

omit [DecidableEq E] in
theorem price_count {S : Finset E} {C : (E → Bool) → ℝ}
    (hq : 0 < q) (d e f : E)
    (h : ∀ {I : Type} [Fintype I] (p : I → ℝ) (x : I → E → Bool),
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∀ i, Even (∑ a ∈ S, (x i a).toNat)) →
      2/3 ≤ sep p x d e → sep p x d f ≤ 2/3 → (∑ i, p i * C (x i)) ≤ 0)
    (x : Fin (3*q) → E → Bool) (he : ∀ i, Even (∑ a ∈ S, (x i a).toNat))
    (hl : (∑ i, if x i d = x i e then 0 else 1 : ℕ) = 2*q)
    (hu : (∑ i, if x i d = x i f then 0 else 1 : ℕ) ≤ 2*q) :
    (∑ i, C (x i)) ≤ 0 := by
  let a := (3 * (q:ℝ))⁻¹
  have hp : 0 < a := by unfold a; positivity
  have ht : (∑ _ : Fin (3*q), a) = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have hq' : a * ((2*q : ℕ) : ℝ) = 2/3 := by
    unfold a
    push_cast
    field_simp
    ring
  have hh := h (fun _ => a) x (fun _ => hp.le) ht he
  simp only [sep,rate,← mul_sum,sep_count,hl,hq',le_refl,true_implies] at hh
  exact nonpos_of_mul_nonpos_right
    (hh ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hp.le).trans_eq hq')) hp

end
end RailBridge.Paired

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- The list depends on the marks and the root test. It works for every
comparison price and for every choice of repairs within the mean budget. -/
theorem Arms.comparison_bound (h : Arms g v p a) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0)
    {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u.val)
    (s : Fin 4) {C : Rest v → (Smaller g v → Bool) → ℝ}
    (hC : ∀ t, StarPrice (star (smooth g a) t) (C t)) (hz : C u = fun _ => 0) :
    ∃ q : ℕ, 0 < q ∧ ∃ x : Fin (3*q) → Smaller g v → Bool,
      (∀ i, Parity (smooth g a) (x i)) ∧
      (∀ i, x i (.inl true) = false) ∧
      (∑ i, (x i (.inl false)).toNat) = 2*q ∧
      (∀ d, d ≠ .inl true → d ∉ star (smooth g a) u → (∑ i, (x i d).toNat) = 2*q) ∧
      (∑ i, ∑ t, C t (x i)) ≤ 0 ∧
      ∀ (w : Smaller g v → ℝ) (H : Fin (3*q) → Finset (Smaller g v)),
        (∀ i b, Away (smooth g a) u (color (x i) b ∪ H i)) →
        ∀ l : ℝ, ∃ j y K, testRows (smooth g a) u (collapse g v p ∘ r) s j y K ∧
          (s = 0 ∨ r 0 = p 0 →
            (∑ i, if y i (.inl false) = y i (.inl true) then 0 else 1 : ℕ) = 2) ∧
          q * (∑ i, (rowExcess w C (y i) (K i) +
            l * (2 - 3 * diff (y i (.inl false)) (y i (.inl true))))) ≤
            6 * (∑ i, ∑ e ∈ H i, w e) + (∑ i, ∑ t, C t (x i)) - (3*q : ℝ) * ∑ e, w e := by
  choose A B F ha hb _ hab _ _ hprice using fun t => (hC t).pairs
  obtain ⟨q,hq,x,hx,hf,hd,he,hm,hpair,hn'⟩ := h.comparison_rows hg hl h6 hn u hu hr hi
    s A B (fun t => ⟨ha t,hb t,hab t⟩)
  have hc : (∑ i, ∑ t, C t (x i)) ≤ 0 := by
    rw [sum_comm]
    refine sum_nonpos fun t _ => ?_
    by_cases ht : t = u
    · simp [ht,hz]
    exact price_count hq (A t) (B t) (F t) (hprice t) x (fun i => hx i _) (hm t ht) (hpair _ _)
  refine ⟨q,hq,x,hx,hf,hd,he,hc,?_⟩
  intro w H hH l
  let cost i := rowExcess w C (x i) (H i) +
    l * (2 - 3 * diff (x i (.inl false)) (x i (.inl true)))
  have hdiff : (∑ i, diff (x i (.inl false)) (x i (.inl true))) = 2 * (q : ℝ) := by
    have hh : ∀ i, diff (x i (.inl false)) (x i (.inl true)) =
        ((x i (.inl false)).toNat : ℝ) := by
      intro i
      rw [hf]
      cases x i (.inl false) <;> norm_num [diff]
    simp only [hh,← Nat.cast_sum,hd,Nat.cast_mul,Nat.cast_ofNat]
  have hsum : (∑ i, cost i) =
      6 * (∑ i, ∑ e ∈ H i, w e) + (∑ i, ∑ t, C t (x i)) - (3*q : ℝ) * ∑ e, w e := by
    simp only [cost,rowExcess,sum_add_distrib,sum_sub_distrib,← mul_sum,hdiff,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    ring
  obtain ⟨j,t,hj,ht,hD,hcost⟩ := select_test hq s
    (fun i => cutState (x i ∘ (collapse g v p ∘ r))) (fun i => x i (.inl false)) cost
    ⟨hn'.1,fun hs => ⟨(hn'.2 hs).1,(hn'.2 hs).2.1⟩⟩ (P := r 0 = p 0) hd (by
      intro hr0 hs
      have hh := (hn'.2 hs).2.2
      rw [hr0,h.at_arm] at hh
      exact hh)
  refine ⟨j,x ∘ t,H ∘ t,⟨hj,fun i => hx _,fun i b => hH _ b,ht⟩,?_,hcost.trans_eq hsum⟩
  intro h0
  refine (sum_congr rfl fun i _ => ?_).trans (hD h0)
  simp only [Function.comp_apply,hf]
  cases x (t i) (.inl false) <;> rfl

#print axioms Arms.comparison_bound
end
end RailBridge.Paired

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {w : E → ℝ}

omit [Fintype V] in
private theorem pay_missing {q : ℕ} (x : Fin (3*q) → E → Bool)
    (b : Bool) (T : Finset E) (n : ℕ)
    (hn : ∀ e ∈ T, (∑ i, if x i e = b then 0 else 1 : ℕ) ≤ n)
    (hw : ∀ e, 0 ≤ w e) :
    (∑ i, ∑ d ∈ T \ color (x i) b, w d) ≤ n * ∑ e ∈ T, w e := by
  simp only [sdiff_eq_filter,sum_filter,color,mem_filter,mem_univ,true_and,ite_not]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun e he => ?_
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn e he) : (_ : ℝ) ≤ n) (hw e)
  simpa only [Nat.cast_sum,sum_mul,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,
    zero_mul,one_mul] using hh

omit [Fintype V] in
/-- One connection can use the fixed edge for free. Each edge of the other
connection needs a repair in at most one third of the rows. -/
theorem comparison_repairs {q : ℕ} (x : Fin (3*q) → E → Bool) {f : E}
    (hf : ∀ i, x i f = false)
    (he : ∀ d, d ≠ f → d ∉ star g u → (∑ i, (x i d).toNat) = 2*q)
    (hw : ∀ e, 0 ≤ w e)
    {T S : Finset E} (ht : Away g u T) (hn : f ∉ T)
    (hs : Away g u (insert f S)) :
    ∃ H : Fin (3*q) → Finset E,
      (∀ i b, Away g u (color (x i) b ∪ H i)) ∧
      (∑ i, ∑ d ∈ H i, w d) ≤ q * ((∑ d ∈ T, w d) + 2 * ∑ d ∈ S, w d) := by
  let R := T \ star g u
  let B := S \ star g u
  let H i := (R \ color (x i) true) ∪ (B \ color (x i) false)
  refine ⟨H,?_,?_⟩
  · intro i b F hF
    have off (d : E) (h1 : (g d).1 ≠ u) (h2 : (g d).2 ≠ u) :
        d ∉ star g u := by simp [star,h1,h2]
    cases b
    · apply hs F
      intro d hd h1 h2
      refine hF d ?_ h1 h2
      rcases mem_insert.mp hd with rfl|hd
      · exact mem_union_left _ (by simp [color,hf])
      by_cases hx : d ∈ color (x i) false
      · exact mem_union_left _ hx
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨hd,off _ h1 h2⟩,hx⟩))
    apply ht F
    intro d hd h1 h2
    refine hF d ?_ h1 h2
    by_cases hx : d ∈ color (x i) true
    · exact mem_union_left _ hx
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨hd,off _ h1 h2⟩,hx⟩))
  have hr (d) (hd : d ∈ R) : (∑ i, if x i d = true then 0 else 1 : ℕ) ≤ q := by
    obtain ⟨hdT,hd'⟩ := mem_sdiff.mp hd
    have hsum : (∑ i, if x i d = true then 0 else 1 : ℕ) + ∑ i, (x i d).toNat = 3*q := by
      rw [← sum_add_distrib]
      have key (b : Bool) : (if b = true then 0 else 1) + b.toNat = 1 := by cases b <;> rfl
      simp only [key,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    rw [he d (fun heq => hn (heq ▸ hdT)) hd'] at hsum
    omega
  have hb (d) (hd : d ∈ B) : (∑ i, if x i d = false then 0 else 1 : ℕ) ≤ 2*q := by
    by_cases h : d = f
    · simp [h,hf]
    have key (b : Bool) : (if b = false then 0 else 1) = b.toNat := by cases b <;> rfl
    simp only [key,he d h (mem_sdiff.mp hd).2,le_refl]
  have dis (i) : Disjoint (R \ color (x i) true) (B \ color (x i) false) := by
    refine disjoint_left.mpr fun e he he' => ?_
    have h1 := (mem_sdiff.mp he).2
    have h2 := (mem_sdiff.mp he').2
    cases h : x i e <;> simp [color,h] at h1 h2
  simp only [H,sum_union (dis _),sum_add_distrib]
  have hR : (∑ d ∈ R, w d) ≤ ∑ d ∈ T, w d :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun d _ _ => hw d)
  have hB : (∑ d ∈ B, w d) ≤ ∑ d ∈ S, w d :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun d _ _ => hw d)
  refine (add_le_add (pay_missing x true R q hr hw) (pay_missing x false B (2*q) hb hw)).trans ?_
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg q)]

#print axioms comparison_repairs

/-- A quartic graph stays connected after deletion of the root and one edge. -/
theorem Quartic.away_erase (hg : Quartic g) (u : V) (d : E) :
    Away g u (univ.erase d) := by
  intro f hf i j hi hj
  by_contra hne
  have hij : i ≠ j := fun he => hne (congrArg f he)
  let F (v : V) := if v = u then u else if f v = f i then i else j
  have hsub : {u,i,j} ⊆ univ.image F := by
    have hu : u ∈ univ.image F := mem_image.mpr ⟨u,mem_univ _,by simp [F]⟩
    have hI : i ∈ univ.image F := mem_image.mpr ⟨i,mem_univ _,by simp [F,hi]⟩
    have hJ : j ∈ univ.image F := mem_image.mpr ⟨j,mem_univ _,by simp [F,hj,Ne.symm hne]⟩
    simp [insert_subset_iff,hu,hI,hJ]
  have hcard := card_le_card hsub
  rw [card_insert_of_not_mem (by simp [Ne.symm hi,Ne.symm hj]),card_pair hij] at hcard
  have hbound := count_crossing_edges hg.cuts (insert d (star g u)) F (by
    intro e he
    rw [mem_insert,not_or] at he
    by_cases ha : (g e).1 = u
    · have hb : (g e).2 = u := by simpa [star,ha] using he.2
      rw [ha,hb]
    have hb : (g e).2 ≠ u := by simpa [star,ha] using he.2
    simp only [F,if_neg ha,if_neg hb,hf e (mem_erase.mpr ⟨he.1,mem_univ _⟩) ha hb])
    (by omega)
  have hsize := card_insert_le d (star g u)
  rw [hg.degree] at hsize
  omega

#print axioms Quartic.away_erase

variable {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- The test with one extra comparison holds at all real multipliers when
the two connection prices fit the budget. -/
theorem Arms.comparison_test (h : Arms g v p a) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0)
    {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u.val)
    (s : Fin 4) {C : Rest v → (Smaller g v → Bool) → ℝ}
    (hC : ∀ t, StarPrice (star (smooth g a) t) (C t)) (hz : C u = fun _ => 0)
    {w : Smaller g v → ℝ} (hw : ∀ d, 0 ≤ w d)
    {T S : Finset (Smaller g v)} (ht : Away (smooth g a) u T) (hnf : Sum.inl true ∉ T)
    (hs : Away (smooth g a) u (insert (.inl true) S))
    {m : ℝ} (hcost : 2 * (∑ d ∈ T, w d) + 4 * (∑ d ∈ S, w d) ≤ (∑ d, w d) + m)
    (l : ℝ) :
    ∃ j y K, testRows (smooth g a) u (collapse g v p ∘ r) s j y K ∧
      (s = 0 ∨ r 0 = p 0 →
        (∑ i, if y i (.inl false) = y i (.inl true) then 0 else 1 : ℕ) = 2) ∧
      (∑ i, (rowExcess w C (y i) (K i) +
        l * (2 - 3 * diff (y i (.inl false)) (y i (.inl true))))) ≤ 3*m := by
  obtain ⟨q,hq,x,_,hf,_,he,hc,huse⟩ := h.comparison_bound hg hl h6 hn u hu hr hi s hC hz
  obtain ⟨H,hH,hpaid⟩ := comparison_repairs x hf he hw ht hnf hs
  obtain ⟨j,y,K,hy,hD,hcost'⟩ := huse w H hH l
  refine ⟨j,y,K,hy,hD,le_of_mul_le_mul_left ?_ (show (0:ℝ) < q by positivity)⟩
  linarith only [hcost',hc,hpaid,mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg q)]

#print axioms Arms.comparison_test
end
end RailBridge.Paired
