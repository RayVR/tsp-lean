import RootTrace

/-!
# Independent changes of marked comparisons

Change each selected even set with probability two thirds.
One change separates each prescribed pair.
The remaining changes keep that comparison fixed.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : E → Option V × Option V} {A B : V → E} {D : Finset V}

/-- Each comparison in the set can change alone with fixed root colors. -/
def FreePairs (g : E → Option V × Option V) (D : Finset V) (A B : V → E) : Prop :=
  ∀ v ∈ D, ∃ q : E → Bool, Parity g q ∧ (∀ e ∈ star g none, q e = false) ∧
    ∀ u ∈ D, (q (A u) ≠ q (B u) ↔ v = u)

omit [Fintype V] [DecidableEq E] in
private theorem clear_bits {R : E → E → Prop} (h : ∀ v ∈ D, ∃ q : E → Bool, Parity g q ∧
    (∀ e ∈ star g none, q e = false) ∧
    (∀ u ∈ D, (q (A u) ≠ q (B u) ↔ v = u)) ∧
    ∀ e d, R e d → q e = q d)
    (x : E → Bool) (hp : Parity g x) :
    ∃ y : E → Bool, Parity g y ∧ (∀ e ∈ star g none, y e = x e) ∧
      (∀ v ∈ D, y (A v) = y (B v)) ∧
      ∀ e d, R e d → x e ≠ x d → y e ≠ y d := by
  let choices := univ.filter fun y : E → Bool =>
    Parity g y ∧ (∀ e ∈ star g none, y e = x e) ∧
      ∀ e d, R e d → x e ≠ x d → y e ≠ y d
  let F (y : E → Bool) := D.filter fun v => y (A v) ≠ y (B v)
  obtain ⟨y,hy,hl⟩ := exists_min_image choices (fun y => (F y).card)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hp,fun _ _ => rfl,fun _ _ _ h => h⟩⟩
  obtain ⟨hpy,hr,he⟩ := (mem_filter.mp hy).2
  refine ⟨y,hpy,hr,?_,he⟩
  intro v hv
  by_contra hn
  obtain ⟨q,hq,hz,hc,ht⟩ := h v hv
  let z (e) := y e ^^ q e
  have hm : z ∈ choices := by
    refine mem_filter.mpr ⟨mem_univ _,hpy.xor hq,fun e h => by simp [z,hz e h,hr e h],?_⟩
    intro e d hd hx
    simpa [z,ht e d hd] using he e d hd hx
  apply (not_lt_of_ge (hl z hm))
  apply card_lt_card
  constructor
  · intro u hu
    obtain ⟨hu,hs⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨hu,?_⟩
    by_cases heq : v = u
    · subst u
      exact hn
    have hh := not_ne_iff.mp (mt (hc u hu).mp heq)
    simpa [z,hh] using hs
  · intro hsub
    have hh := (mem_filter.mp (hsub (show v ∈ F y from mem_filter.mpr ⟨hv,hn⟩))).2
    exact hh ((show ∀ a b c d : Bool, a ≠ b → c ≠ d → (a ^^ c) = (b ^^ d) by decide)
      _ _ _ _ hn ((hc v hv).2 rfl))

omit [Fintype V] [DecidableEq E] in
theorem FreePairs.clear (h : FreePairs g D A B) (x : E → Bool) (hp : Parity g x) :
    ∃ y : E → Bool, Parity g y ∧ (∀ e ∈ star g none, y e = x e) ∧
      ∀ v ∈ D, y (A v) = y (B v) := by
  obtain ⟨y,hy,he,hm,_⟩ := clear_bits (R := fun _ _ : E => False)
    (A := A) (B := B) (D := D) (fun v hv => by
      obtain ⟨q,hq,hr,hb⟩ := h v hv
      exact ⟨q,hq,hr,hb,by simp⟩) x hp
  exact ⟨y,hy,he,hm⟩

/-- Select a finite set of changes. Each mark sees exactly one.
Every interior comparison sees at least one. -/
theorem FreePairs.changes (h : FreePairs g D A B)
    (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g) (hc : SixCuts g) (o : V) :
    ∃ T : Finset (E → Bool),
      (∀ q ∈ T, Parity g q ∧ ∀ e ∈ star g none, q e = false) ∧
      (∀ v ∈ D, ∃! q, q ∈ T ∧ q (A v) ≠ q (B v)) ∧
      ∀ e d, e ≠ d → e ∉ star g none → ∃ q ∈ T, q e ≠ q d := by
  choose! Q hp hr hq using h
  let K := univ.filter fun q : E → Bool =>
    Parity g q ∧ (∀ e ∈ star g none, q e = false) ∧ ∀ v ∈ D, q (A v) = q (B v)
  refine ⟨D.image Q ∪ K,?_,?_,?_⟩
  · intro q ht
    rcases mem_union.mp ht with h'|h'
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h'
      exact ⟨hp v hv,hr v hv⟩
    obtain ⟨ha,hb,_⟩ := (mem_filter.mp h').2
    exact ⟨ha,hb⟩
  · intro v hv
    refine ⟨Q v,⟨mem_union_left _ (mem_image_of_mem _ hv),(hq v hv v hv).2 rfl⟩,?_⟩
    rintro q ⟨ht,hne⟩
    rcases mem_union.mp ht with h'|h'
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
      exact congrArg Q ((hq u hu v hv).mp hne)
    exact (hne ((mem_filter.mp h').2.2.2 v hv)).elim
  intro e d hne he
  by_contra! hn
  letI : Nonempty (RootColors g (fun _ => false)) :=
    ⟨fun _ => false,by intro; simp,fun _ _ => rfl⟩
  have hs := root_pair_zero h4 hg hc o (fun _ => false) hne he
  have hall (x : RootColors g (fun _ => false)) : x.val e = x.val d := by
    by_contra hd
    obtain ⟨y,hy,hz,hu,ht⟩ := clear_bits (D := D) (A := A) (B := B)
      (R := fun a b => a = e ∧ b = d)
      (fun v hv => ⟨Q v,hp v hv,hr v hv,hq v hv,by
        rintro _ _ ⟨rfl,rfl⟩
        exact hn _ (mem_union_left _ (mem_image_of_mem _ hv))⟩) x.val x.property.1
    have hk : y ∈ K :=
      mem_filter.mpr ⟨mem_univ _,hy,fun a ha => (hz a ha).trans (x.property.2 a ha),hu⟩
    exact ht e d ⟨rfl,rfl⟩ hd (hn y (mem_union_right _ hk))
  simp_rw [hall,shade_square] at hs
  have hpos : 0 < (Fintype.card (RootColors g (fun _ => false)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  exact hpos.ne' hs

#print axioms FreePairs.changes

end
end RailBridge.Paired


/-!
# The sign product after independent changes

Select each change with probability two thirds.
If exactly n changes separate two edges, the mean sign product is (−1/3)ⁿ.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {E V : Type} [Fintype E] [DecidableEq V]
    {g : E → Option V × Option V}

theorem shade_change (a b c d : Bool) :
    shade (a ^^ c) * shade (b ^^ d) = shade a * shade b * (shade c * shade d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [shade]

theorem change_signs (T : Finset (E → Bool))
    (h : ∀ q ∈ T, Parity g q ∧ ∀ e ∈ star g none, q e = false) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Parity g (x i)) ∧
      (∀ i, ∀ e ∈ star g none, x i e = false) ∧
      ∀ e d, ∑ i, p i * (shade (x i e) * shade (x i d)) =
        (-1/3 : ℝ) ^ (T.filter fun q => q e ≠ q d).card := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,fun _ => 1,fun _ _ => false,fun _ => zero_le_one,by simp,
      fun _ _ => by simp,fun _ _ _ => rfl,by simp [shade]⟩
  | @insert q T hq ih =>
    obtain ⟨I,hI,p,x,hp,ht,hx,hr,hs⟩ := ih fun a ha => h _ (mem_insert_of_mem ha)
    obtain ⟨hq',hz⟩ := h q (mem_insert_self _ _)
    let v : Bool × I → ℝ := fun a => if a.1 then 2/3 * p a.2 else 1/3 * p a.2
    let y : Bool × I → E → Bool :=
      fun a e => if a.1 then x a.2 e ^^ q e else x a.2 e
    refine ⟨_,inferInstance,v,y,?_,?_,?_,?_,?_⟩
    · rintro ⟨_|_,i⟩ <;> simp only [v,Bool.false_eq_true,if_false,if_true] <;>
        exact mul_nonneg (by norm_num) (hp i)
    · simp only [v,Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,if_false,
        if_true,← mul_sum,ht]
      norm_num
    · rintro ⟨_|_,i⟩
      · exact hx i
      exact (hx i).xor hq'
    · rintro ⟨_|_,i⟩ e he <;> simp [y,hr i e he,hz e he]
    intro e d
    have he : shade (q e) * shade (q d) = if q e ≠ q d then -1 else 1 := by
      cases q e <;> cases q d <;> norm_num [shade]
    rw [Fintype.sum_prod_type,Fintype.sum_bool,filter_insert]
    simp only [v,y,Bool.false_eq_true,if_false,if_true,shade_change,he]
    rw [show (∑ i, 2/3 * p i * (shade (x i e) * shade (x i d) *
          (if q e ≠ q d then -1 else 1))) =
        2/3 * (∑ i, p i * (shade (x i e) * shade (x i d))) *
          (if q e ≠ q d then -1 else 1) by
        simp only [mul_sum,sum_mul,mul_assoc],
      show (∑ i, 1/3 * p i * (shade (x i e) * shade (x i d))) =
        1/3 * (∑ i, p i * (shade (x i e) * shade (x i d))) by simp only [mul_sum,mul_assoc],
      hs]
    by_cases hd : q e ≠ q d
    · rw [if_pos hd,if_pos hd,card_insert_of_not_mem (fun hm => hq (mem_filter.mp hm).1),
        pow_succ]
      ring
    rw [if_neg hd,if_neg hd]
    ring

#print axioms change_signs

omit [Fintype E] in
theorem mean_bit (x : Fin 4 → E → Bool)
    (hz : ∀ e, x 0 e = false) (hx : ∀ e, x 3 e = (x 1 e ^^ x 2 e))
    (s : Fin 4) (e d : E) :
    -1/3 ≤ (∑ i, omitState s i * (shade (x i e) * shade (x i d))) ∧
    (∑ i, omitState s i * (shade (x i e) * shade (x i d))) ≤ 1 := by
  let f (j) := shade (x j e) * shade (x j d)
  have hf (j) : -1 ≤ f j ∧ f j ≤ 1 := by
    unfold f
    cases x j e <;> cases x j d <;> norm_num [shade]
  have he : ∑ j, f j = (1 + f 1) * (1 + f 2) := by
    have h₀ : f 0 = 1 := by simp [f,hz,shade]
    have h₃ : f 3 = f 1 * f 2 := by simp only [f,hx,shade_change]
    rw [Fin.sum_univ_four,h₀,h₃]
    ring
  have hm : (∑ j, omitState s j * f j) = (∑ j, f j) / 3 - f s / 3 := by
    have hu (j) : omitState s j * f j = f j / 3 - (if s = j then f j / 3 else 0) := by
      unfold omitState
      split <;> ring
    simp only [hu,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,sum_div]
  change -1/3 ≤ ∑ j, omitState s j * f j ∧ (∑ j, omitState s j * f j) ≤ 1
  rw [hm]
  constructor
  · have hh := mul_nonneg (show 0 ≤ 1 + f 1 by linarith [hf 1])
      (show 0 ≤ 1 + f 2 by linarith [hf 2])
    linarith [hf s]
  have hu := sum_le_sum (s := univ) (fun j _ =>
    (show f j - (if s = j then f j else 0) ≤ 1 - (if s = j then (1:ℝ) else 0) from by
      split <;> simp [hf j]))
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hu
  norm_num at hu
  linarith

theorem omitState_sum (s : Fin 4) : ∑ j, omitState s j = 1 := by
  have he (j) : omitState s j = 1/3 - if s = j then 1/3 else 0 := by
    unfold omitState
    split <;> norm_num
  norm_num [he,sum_sub_distrib]

theorem bit_range (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : -1/3 ≤ t) (ht' : t ≤ 1) :
    -1/3 ≤ (-1/3 : ℝ)^n * t ∧ (-1/3 : ℝ)^n * t ≤ 1/9 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    by_cases h : n = 0
    · simp only [h,pow_zero,one_mul]
      constructor <;> linarith
    obtain ⟨ha,hb⟩ := ih (Nat.pos_of_ne_zero h)
    constructor <;> linarith

#print axioms bit_range


end
end RailBridge.Paired

/-!
# Free comparisons and a prescribed omission at the root

Two even extensions with equal colors on the selected pairs give four
root states by addition modulo two. Independent changes preserve the root.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {g : E → Option V × Option V} {A B : V → E} {D : Finset V} {r : Fin 4 → E}

theorem FreePairs.basis (h : FreePairs g D A B) (hg : Quartic g) (hr : Ports g r) (o : V) :
    ∃ x : Fin 4 → E → Bool, (∀ s, Parity g (x s)) ∧ (∀ s, cutState (x s ∘ r) = s) ∧
      (∀ s, ∀ v ∈ D, x s (A v) = x s (B v)) ∧
      (∀ e, x 0 e = false) ∧ ∀ e, x 3 e = (x 1 e ^^ x 2 e) := by
  have fill (s) : ∃ y : E → Bool, Parity g y ∧ (∀ j, y (r j) = pattern s j) ∧
      ∀ v ∈ D, y (A v) = y (B v) := by
    let u := pattern s ∘ Function.invFun r
    have he : ∀ j, u (r j) = pattern s j :=
      fun j => congrArg (pattern s) (Function.leftInverse_invFun hr.1 j)
    have hu : Even (∑ e ∈ star g none, (u e).toNat) := by
      rw [← hr.2,sum_image hr.1.injOn]
      simp_rw [he]
      exact pattern_even _
    obtain ⟨y⟩ := RootColors.nonempty_of_even o hg hu
    obtain ⟨z,hz,hz',hd⟩ := h.clear y.val y.property.1
    refine ⟨z,hz,fun j => ?_,hd⟩
    have hm : r j ∈ star g none := by rw [← hr.2]; exact mem_image_of_mem _ (mem_univ _)
    exact (hz' _ hm).trans ((y.property.2 _ hm).trans (he j))
  obtain ⟨p,hp,h1,hp'⟩ := fill 1
  obtain ⟨q,hq,h2,hq'⟩ := fill 2
  let x : Fin 4 → E → Bool := ![fun _ => false,p,q,fun e => p e ^^ q e]
  refine ⟨x,?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro s
    fin_cases s
    · intro v
      simp [x]
    · exact hp
    · exact hq
    exact hp.xor hq
  · have ht : (x 3 ∘ r) = fun i => pattern 1 i ^^ pattern 2 i :=
      funext fun i => congrArg₂ Bool.xor (h1 i) (h2 i)
    intro s
    fin_cases s
    · rfl
    · change cutState (x 1 ∘ r) = 1
      rw [show x 1 ∘ r = pattern 1 from funext h1,pattern_state]
    · change cutState (x 2 ∘ r) = 2
      rw [show x 2 ∘ r = pattern 2 from funext h2,pattern_state]
    change cutState (x 3 ∘ r) = 3
    rw [ht]
    decide
  · intro s v hv
    fin_cases s
    · rfl
    · exact hp' v hv
    · exact hq' v hv
    exact congrArg₂ Bool.xor (hp' v hv) (hq' v hv)

#print axioms FreePairs.basis

/-- The lower limit on each sign product gives the upper limit on separation. -/
theorem FreePairs.law (h : FreePairs g D A B) (h4 : 4 ≤ Fintype.card (Option V))
    (hg : Quartic g) (hc : SixCuts g) (hr : Ports g r) (o : V) (s : Fin 4) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Parity g (x i)) ∧
      (∀ j, (∑ i, if cutState (x i ∘ r) = j then p i else 0) = omitState s j) ∧
      (∀ v ∈ D, sep p x (A v) (B v) = 2/3) ∧
      (∀ e d, e ≠ d → e ∉ star g none → 4/9 ≤ sep p x e d ∧ sep p x e d ≤ 2/3) ∧
      ∀ e d, e ≠ d → e ∉ star g none →
        (∑ i, p i * (shade (x i e) * shade (x i d))) ≤ 1/9 := by
  obtain ⟨T,hT,hm,ha⟩ := h.changes h4 hg hc o
  obtain ⟨I,hI,p,y,hp,ht,hy,hz,hs⟩ := change_signs T hT
  obtain ⟨a,hp',hr',hu,h0,h3⟩ := h.basis hg hr o
  let u (i : I × Fin 4) := p i.1 * omitState s i.2
  let x (i : I × Fin 4) (e) := y i.1 e ^^ a i.2 e
  have hu' : (∑ i, u i) = 1 := by
    simp only [Fintype.sum_prod_type,u,← mul_sum,omitState_sum,mul_one,ht]
  have he (e d : E) : (∑ i, u i * (shade (x i e) * shade (x i d))) =
      (-1/3 : ℝ) ^ (T.filter fun q => q e ≠ q d).card *
      ∑ j, omitState s j * (shade (a j e) * shade (a j d)) := by
    rw [Fintype.sum_prod_type,← hs,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by
      dsimp [u,x]
      rw [shade_change]
      ring
  have hsep (e d : E) : sep u x e d =
      (1 - ∑ i, u i * (shade (x i e) * shade (x i d))) / 2 := by
    have ht (b c : Bool) : diff b c = (1 - shade b * shade c) / 2 := by
      cases b <;> cases c <;> norm_num [diff,shade]
    simp only [sep,rate,ht,← mul_div_assoc,← sum_div,mul_sub,mul_one,sum_sub_distrib,hu']
  have hpair (e d) (hed : e ≠ d) (hne : e ∉ star g none) :
      -1/3 ≤ (∑ i, u i * (shade (x i e) * shade (x i d))) ∧
      (∑ i, u i * (shade (x i e) * shade (x i d))) ≤ 1/9 := by
    rw [he]
    obtain ⟨q,hq,hq'⟩ := ha e d hed hne
    exact bit_range _ (card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hq'⟩⟩) _
      (mean_bit a h0 h3 s e d).1 (mean_bit a h0 h3 s e d).2
  refine ⟨_,inferInstance,u,x,?_,hu',fun i => (hy i.1).xor (hp' i.2),?_,?_,?_,
    fun e d hd hn => (hpair e d hd hn).2⟩
  · exact fun i => mul_nonneg (hp _) (by unfold omitState; split <;> norm_num)
  · intro j
    have hi (i : I × Fin 4) : cutState (x i ∘ r) = i.2 := by
      rw [show x i ∘ r = a i.2 ∘ r from funext fun k => by
        have hk : r k ∈ star g none := by rw [← hr.2]; exact mem_image_of_mem _ (mem_univ _)
        simp [x,hz i.1 _ hk]]
      exact hr' _
    simp only [hi,u,Fintype.sum_prod_type,sum_ite_eq',mem_univ,if_true,← sum_mul,ht,one_mul]
  · intro v hv
    obtain ⟨q,hq,hq'⟩ := hm v hv
    have hf : T.filter (fun t => t (A v) ≠ t (B v)) = {q} :=
      eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr hq,fun a ha => hq' _ (mem_filter.mp ha)⟩
    rw [hsep,he,hf]
    simp only [hu _ v hv,shade_square,mul_one,omitState_sum,card_singleton,pow_one]
    norm_num
  intro e d hd hn
  rw [hsep]
  constructor <;> linarith [hpair e d hd hn]

#print axioms FreePairs.law

end
end RailBridge.Paired
