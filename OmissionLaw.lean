import OmissionRates
import SelectiveLaw
import PreferredRows

/-!
# State prices with arbitrary omissions

One omitted edge fixes its separation from each other edge.
The opposite pair at a star has the same separation by parity.
Thus each local charge at a vertex with an omission has a known mean.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {M : V → Finset E} {C : V → (E → Bool) → ℝ}
    {u : V} {r : Fin 4 → E} {s : Fin 4} {p : I → ℝ} {x : I → E → Bool} {D : Finset E}

omit [Fintype E] in
theorem omitted_rate
    (hz : ∀ d ∈ D, ∀ i, x i d = false)
    (hf : ∀ a, (∑ i, if x i a then p i else 0) = if a ∈ D then 0 else 2/3)
    (a b : E) (h : a ∈ D ∨ b ∈ D) :
    sep p x a b = if a ∈ D ∧ b ∈ D then 0 else 2/3 := by
  rcases h with ha|hb
  · simp only [sep,rate,hz a ha,ha,true_and,← hf]
    refine sum_congr rfl fun i _ => ?_
    cases he : x i b <;> simp [diff,he]
  simp only [sep,rate,hz b hb,hb,and_true,← hf]
  refine sum_congr rfl fun i _ => ?_
  cases he : x i a <;> simp [diff,he]

omit [Fintype V] in
private theorem opposite_sep (hx : ∀ i, Parity g (x i)) {v : V} {a b c d : E}
    (hab : a ≠ b) (hcd : c ≠ d) (hs : {a,b} ⊆ star g v)
    (hc : star g v \ {a,b} = {c,d}) :
    sep p x a b = sep p x c d := by
  unfold sep rate
  refine sum_congr rfl fun i _ => congrArg (p i * ·) ?_
  have he := hx i v
  rw [← sum_sdiff hs,hc,sum_pair hab,sum_pair hcd] at he
  revert he
  cases ha : x i a <;> cases hb : x i b <;> cases hc' : x i c <;> cases hd : x i d <;>
    norm_num [diff,ha,hb,hc',hd,Nat.even_iff]

omit [Fintype V] in
private theorem omitted_pair (hg : Quartic g) (hx : ∀ i, Parity g (x i))
    (hz : ∀ d ∈ D, ∀ i, x i d = false)
    (hf : ∀ a, (∑ i, if x i a then p i else 0) = if a ∈ D then 0 else 2/3)
    {v : V} (ht : ¬ Disjoint (star g v) D) {a b : E} (hab : a ≠ b) (hs : {a,b} ⊆ star g v) :
    2 - 3 * sep p x a b =
      if {a,b} ⊆ D ∨ star g v \ {a,b} ⊆ D then (2:ℝ) else 0 := by
  obtain ⟨c,d,hcd,hc⟩ := card_eq_two.mp
    (show (star g v \ {a,b}).card = 2 by rw [card_sdiff hs,hg.degree,card_pair hab])
  have he := opposite_sep (p := p) hx hab hcd hs hc
  rw [hc]
  simp only [insert_subset_iff,singleton_subset_iff]
  by_cases h : a ∈ D ∧ b ∈ D
  · rw [omitted_rate hz hf a b (.inl h.1)]
    simp [h]
  by_cases h' : c ∈ D ∧ d ∈ D
  · rw [he,omitted_rate hz hf c d (.inl h'.1)]
    simp [h']
  rw [if_neg (not_or.mpr ⟨h,h'⟩)]
  by_cases ha : a ∈ D ∨ b ∈ D
  · rw [omitted_rate hz hf _ _ ha,if_neg h]
    norm_num
  obtain ⟨e,hv,hd⟩ := not_disjoint_iff.mp ht
  have hh : e ∈ star g v \ {a,b} := mem_sdiff.mpr ⟨hv,by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact ha (.inl hd)
    · exact ha (.inr hd)⟩
  rw [hc,mem_insert,mem_singleton] at hh
  have hb : c ∈ D ∨ d ∈ D := by
    rcases hh with rfl|rfl
    · exact .inl hd
    · exact .inr hd
  rw [he,omitted_rate hz hf _ _ hb,if_neg h']
  norm_num

/-- Prescribe a family of even sets on the split graph. An odd cut
can receive its required coverage from different rows. The price
and root bounds hold for the complete distribution. -/
theorem PairCharges.reserve_law
    (P : PairCharges g u C) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    {m : V → Fin 3} (hm : ∀ v, Disjoint (star g v) D → ∀ j, j ≠ m v → P.a v j ≤ 0)
    (hm₀ : s ≠ 0 → M u = {r 0,r s})
    (hm₁ : ∀ v, v ≠ u → M v = {P.d v 0,P.d v (m v).succ})
    (hM : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hd₀ : (star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
      (s ≠ 0 ∧ (star g u ∩ D).card = 2 ∧ r 0 ∉ D))
    {n k : ℕ} {S : Fin n → Finset (E ⊕ V)} (hS : ∀ i, EvenState (manySplit g id M) (S i))
    (hD : ∀ i, Disjoint (S i) (D.image Sum.inl)) (hn : 0 < n+k)
    (hc : ∀ U, Odd (border (manySplit g id M) U \ D.image Sum.inl).card →
      2*n+3*k ≤ (border (manySplit g id M) U \ D.image Sum.inl).card * k +
        ∑ i, (S i ∩ border (manySplit g id M) U).card) :
    ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (y : J → E → Bool),
      p ∈ stdSimplex ℝ J ∧ (∀ i, Parity g (y i)) ∧
      RootMass s p (fun i => cutState (y i ∘ r)) ∧
      (∀ d ∈ D, ∀ i, y i d = false) ∧
      (∀ a, (∑ i, if y i a then p i else 0) = if a ∈ D then 0 else 2/3) ∧
      (∀ i e f, e ≠ f → (∃ U, (border (manySplit g id M) U \ D.image Sum.inl).card = 3 ∧
        Sum.inl e ∈ border (manySplit g id M) U \ D.image Sum.inl ∧
        Sum.inl f ∈ border (manySplit g id M) U \ D.image Sum.inl) →
        y i e = false → y i f = true) ∧
      (∀ f : (E → Bool) → ℝ, (∀ z, 0 ≤ f z) →
        (∑ i, f (fun e => decide (Sum.inl e ∈ S i))) / (3*((n:ℝ)+k)) ≤ ∑ i, p i * f (y i)) ∧
      ∀ v, (∑ i, p i * C v (y i)) ≤
        ∑ j : Fin 3, if {P.d v 0,P.d v j.succ} ⊆ D ∨ star g v \ {P.d v 0,P.d v j.succ} ⊆ D
          then 2 * P.a v j else 0 := by
  obtain ⟨q,hq,Y,hY,hcount,hpin⟩ :=
    preferred_rows (manySplit_loopless hl id M) hS hD hn hc
  let X (i) := univ.filter fun e => Sum.inl e ∈ Y i
  have hx (i) : EvenState g (X i) := manySplit_project_edges _ id M (hY i)
  have hfreq (a) : (∑ i, if a ∈ X i then 1 else 0) = q * (if a ∈ D then 0 else 2) := by
    simpa [X] using hcount (Sum.inl a)
  have hmark (v) : (∑ i, if Odd (X i ∩ M v).card then 1 else 0) = q * 2 := by
    have hd : ∀ i j, i ≠ j → id i = id j → Disjoint (M i) (M j) :=
      fun _ _ h h' => (h h').elim
    have hbit (i) : Sum.inr v ∈ Y i ↔ Odd (X i ∩ M v).card :=
      manySplit_project_pair _ hl id M (fun j => (hM j).1) hd (hY i) v
    simpa [hbit] using hcount (Sum.inr v)
  have hpair (v : V) := odd_rate_pair (p := fun e => if e ∈ D then 0 else 2)
    (v := v) hg hx hfreq (.inr (fun e _ => by by_cases he : e ∈ D <;> simp [he]))
  obtain ⟨p,y,⟨hbits,hmass⟩,hp,he,hroot,hsep,hzero,hrate⟩ :=
    P.law_on_sets hr hi s (m := m) hm₀ hm₁ (D := D) (S := ∅) hd₀ (by simp)
      hq (X := X) ⟨hx,by simpa using hfreq,fun v => (hmark v).trans (mul_comm ..),hpair⟩
  simp at hrate
  refine ⟨_,inferInstance,p,y,hp,he,hroot,hzero,hrate,?_,?_,fun v => ?_⟩
  · rintro i e f hne ⟨U,hc',he',hf'⟩ hi
    apply (hbits i f).mpr
    exact omission_three_cut hl hM hx hfreq hmark U hc' hne he' hf' i (by
      intro h
      simpa [hi] using (hbits i e).mpr h)
  · intro f hf
    have hproj (i) : y i = (fun e => decide (Sum.inl e ∈ Y i)) := by
      funext e
      apply Bool.eq_iff_iff.mpr
      simp [hbits,X]
    specialize hpin (fun T => f (fun e => decide (Sum.inl e ∈ T))) (fun _ => hf _)
    simp only [hproj,hmass,← mul_sum]
    simpa only [div_eq_inv_mul] using hpin
  rw [P.mean hp he]
  refine sum_le_sum fun j _ => ?_
  have hv (i) : P.d v i ∈ star g v := P.star_eq v ▸ mem_image_of_mem _ (mem_univ i)
  have hs : {P.d v 0,P.d v j.succ} ⊆ star g v := by simp [insert_subset_iff,hv]
  have hne := (P.inj v).ne (Fin.succ_ne_zero j).symm
  by_cases hd : Disjoint (star g v) D
  · have hnot : ¬ ({P.d v 0,P.d v j.succ} ⊆ D ∨ star g v \ {P.d v 0,P.d v j.succ} ⊆ D) := by
      rintro (h|h)
      · exact disjoint_left.mp hd (hv 0) (h (mem_insert_self _ _))
      have hcard : (star g v \ {P.d v 0,P.d v j.succ}).card = 2 := by
        rw [card_sdiff hs,hg.degree,card_pair hne]
      obtain ⟨e,he'⟩ := card_pos.mp (show 0 < _ by rw [hcard]; decide)
      exact disjoint_left.mp hd (mem_sdiff.mp he').1 (h he')
    rw [if_neg hnot]
    rcases le_or_gt (P.a v j) 0 with hn|hn
    · exact mul_nonpos_of_nonpos_of_nonneg hn (by linarith [(hsep v j).1])
    have hu : v ≠ u := by intro h; simp [h,P.root] at hn
    have hj : j = m v := by_contra fun h => not_le_of_gt hn (hm v hd j h)
    rw [(hsep v j).2 hu hj]
    norm_num
  rw [omitted_pair hg he hzero hrate hd hne hs]
  split <;> simp [mul_comm]

#print axioms PairCharges.reserve_law

/-- No restriction on the number or positions of the omissions.
Only vertices without an omission need a bound on the signs of the prices.
Each covered pair contributes twice its signed coefficient. -/
theorem PairCharges.omission_law
    (P : PairCharges g u C) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    {m : V → Fin 3} (hm : ∀ v, Disjoint (star g v) D → ∀ j, j ≠ m v → P.a v j ≤ 0)
    (hm₀ : s ≠ 0 → M u = {r 0,r s})
    (hm₁ : ∀ v, v ≠ u → M v = {P.d v 0,P.d v (m v).succ})
    (hM : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hd₀ : (star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
      (s ≠ 0 ∧ (star g u ∩ D).card = 2 ∧ r 0 ∉ D))
    (hc : ∀ U, (border (manySplit g id M) U \ D.image Sum.inl).card ≠ 1) :
    ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (y : J → E → Bool),
      p ∈ stdSimplex ℝ J ∧ (∀ i, Parity g (y i)) ∧
      RootMass s p (fun i => cutState (y i ∘ r)) ∧
      (∀ d ∈ D, ∀ i, y i d = false) ∧
      (∀ a, (∑ i, if y i a then p i else 0) = if a ∈ D then 0 else 2/3) ∧
      (∀ i e f, e ≠ f → (∃ U, (border (manySplit g id M) U \ D.image Sum.inl).card = 3 ∧
        Sum.inl e ∈ border (manySplit g id M) U \ D.image Sum.inl ∧
        Sum.inl f ∈ border (manySplit g id M) U \ D.image Sum.inl) →
        y i e = false → y i f = true) ∧
      ∀ v, (∑ i, p i * C v (y i)) ≤
        ∑ j : Fin 3, if {P.d v 0,P.d v j.succ} ⊆ D ∨ star g v \ {P.d v 0,P.d v j.succ} ⊆ D
          then 2 * P.a v j else 0 := by
  obtain ⟨J,hJ,p,y,hp,he,hroot,hz,hf,htri,_,hv⟩ :=
    P.reserve_law hg hl hr hi hm hm₀ hm₁ hM hd₀ (S := fun _ : Fin 0 => ∅)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (k := 1) (by decide) (by
        intro U ho
        have := hc U
        rw [Nat.odd_iff] at ho
        omega)
  exact ⟨J,hJ,p,y,hp,he,hroot,hz,hf,htri,hv⟩

#print axioms PairCharges.omission_law
end
end RailBridge.Paired
