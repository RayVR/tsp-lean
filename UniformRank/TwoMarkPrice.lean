import UniformRank.TwoMarks
import PriceRays

/-!
# The price of an atom with two prescribed marks

At each of two distinct vertices, the law separates a chosen pair with probability
two thirds. All other vertices except the root retain their uniform state law.
The same law gives a nonpositive mean sign product for every pair of distinct
interior edges.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

private theorem uniform_state_mean {E I : Type} [DecidableEq E] [Fintype I]
    (p : I → ℝ) (x : I → E → Bool) (r : Fin 4 → E) (z : Fin 4 → ℝ)
    (hp : ∑ i, p i = 1)
    (heven : ∀ i, Even (∑ j, (x i (r j)).toNat))
    (hsep : ∀ j : Fin 3, sep p x (r 0) (r j.succ) = 1 / 2) :
    ∑ i, p i * z (cutState (x i ∘ r)) = (∑ s, z s) / 4 := by
  let u : Fin 4 → ℝ := fun s =>
    ∑ i, if cutState (x i ∘ r) = s then p i else 0
  have hav (q : Fin 4 → ℝ) :
      ∑ s, u s * q s = ∑ i, p i * q (cutState (x i ∘ r)) :=
    state_average (p := p) (f := fun i => cutState (x i ∘ r))
      (u := u) (fun _ => rfl) q
  have hu : ∑ s, u s = 1 := by
    simpa using (hav (fun _ => 1)).trans (by simpa using hp)
  have hj (j : Fin 3) : ∑ s, u s * stateDiff s j.succ = 1 / 2 := by
    rw [hav]
    calc
      (∑ i, p i * stateDiff (cutState (x i ∘ r)) j.succ) =
          sep p x (r 0) (r j.succ) := by
        unfold sep rate
        apply sum_congr rfl
        intro i _
        have h := state_same (x i ∘ r) (heven i) j
        change p i * stateDiff _ _ = p i * diff ((x i ∘ r) 0) ((x i ∘ r) j.succ)
        simp only [stateDiff, diff, h]
      _ = 1 / 2 := hsep j
  have h₁ : u 2 + u 3 = 1 / 2 := by
    simpa +decide [Fin.sum_univ_four, stateDiff] using hj 0
  have h₂ : u 1 + u 3 = 1 / 2 := by
    simpa +decide [Fin.sum_univ_four, stateDiff] using hj 1
  have h₃ : u 1 + u 2 = 1 / 2 := by
    simpa +decide [Fin.sum_univ_four, stateDiff] using hj 2
  have hus (s : Fin 4) : u s = 1 / 4 := by
    rw [Fin.sum_univ_four] at hu
    fin_cases s <;> linarith! only [hu,h₁,h₂,h₃]
  rw [← hav]
  simp_rw [hus]
  rw [← mul_sum]
  ring

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {C : Option V → (E → Bool) → ℝ}

/-- The selected pair charges remove marked sites without increasing the mean price. -/
theorem pair_charge_mean (h0 : C none = fun _ => 0)
    (hC : ∀ v, StarPrice (star g v) (C v)) {D : Finset V} {t : ℝ}
    (ht : StarPriceSum g
      (fun v => if v ∈ D.image some then fun _ => 0 else C v) t) :
    ∃ A B : V → E,
      (∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v) ∧
      ∀ p : EvenColors g → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      (∀ v ∈ D, sep p Subtype.val (A v) (B v) = 2 / 3) →
      (∀ v, ∀ e ∈ star g (some v), ∀ f ∈ star g (some v),
        sep p Subtype.val e f ≤ 2 / 3) →
      (∀ v ∉ D, ∀ e ∈ star g (some v), ∀ f ∈ star g (some v), e ≠ f →
        sep p Subtype.val e f = 1 / 2) →
      ∑ i, p i * ∑ v, C v i.val ≤ t / 4 := by
  choose A B F hA hB hF hAB hAF hBF a b ha hb hcap hmean using
    fun v => (hC (some v)).pair_charge
  refine ⟨A, B, fun v => ⟨hA v, hB v, hAB v⟩, ?_⟩
  intro p hp hp1 hmark hupper hhalf
  obtain ⟨r, z, hr, rfl⟩ := ht
  have hzero (v : V) (hv : v ∈ D) (s : Fin 4) : z v s = 0 := by
    let x : E → Bool := pattern s ∘ Function.invFun (r v)
    have hx : x ∘ r v = pattern s :=
      funext fun j => congrArg (pattern s) (Function.leftInverse_invFun (hr v).1 j)
    symm
    simpa [hv, x, hx, pattern_state] using (hr v).2.2 x
  have hpaid (v : V) (hv : v ∈ D) :
      ∑ i, p i * C (some v) i.val ≤ 0 := by
    have hm := hmean v p Subtype.val hp hp1 (fun i => i.property (some v))
    have hu := hupper v (A v) (hA v) (F v) (hF v)
    have hb' : b v * (3 * sep p Subtype.val (A v) (F v) - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hb v) (by linarith only [hu])
    rw [hmark v hv] at hm
    linarith only [hm, hb']
  have hfree (v : V) (hv : v ∉ D) :
      ∑ i, p i * C (some v) i.val = (∑ s, z v s) / 4 := by
    have hread (x : E → Bool) : C (some v) x = z v (cutState (x ∘ r v)) := by
      simpa [hv] using (hr v).2.2 x
    simp_rw [hread]
    apply uniform_state_mean p Subtype.val (r v) (z v) hp1
    · exact fun i => star_bits_even (hr v).1 (hr v).2.1 i
    · intro j
      apply hhalf v hv
      · rw [← (hr v).2.1]
        exact mem_image_of_mem _ (mem_univ 0)
      · rw [← (hr v).2.1]
        exact mem_image_of_mem _ (mem_univ j.succ)
      · exact (hr v).1.ne (Fin.succ_ne_zero j).symm
  have hsite (v : V) :
      ∑ i, p i * C (some v) i.val ≤ (∑ s, z v s) / 4 := by
    by_cases hv : v ∈ D
    · rw [show (∑ s, z v s) = 0 by simp [hzero v hv]]
      simpa using hpaid v hv
    · exact (hfree v hv).le
  simp_rw [Fintype.sum_option, h0, zero_add, mul_sum]
  rw [sum_comm]
  calc
    (∑ v, ∑ i, p i * C (some v) i.val) ≤ ∑ v, (∑ s, z v s) / 4 :=
      sum_le_sum fun v _ => hsite v
    _ = (∑ v, ∑ s, z v s) / 4 := by rw [sum_div]

#print axioms pair_charge_mean

end
end RailBridge.Paired

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}


private theorem nonneg_four (hn : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hs : SixCuts g) (a b e f : E) :
    0 ≤ ∑ i : EvenColors g, signPair i.val a b * signPair i.val e f := by
  letI : Nonempty (EvenColors g) := ⟨⟨fun _ => false,by intro; simp⟩⟩
  have h := (even_sign_law hn hg hs).2.2.2.2.1 a b e f
  simp only [← Finset.mul_sum] at h
  simp only [signPair,← mul_assoc]
  exact nonneg_of_mul_nonneg_right h (by positivity)

omit [Fintype V] in
private theorem sep_sign {p : EvenColors g → ℝ} (hp : ∑ i, p i = 1) (e f : E) :
    2 * sep p Subtype.val e f = 1 - ∑ i, p i * signPair i.val e f := by
  unfold sep rate
  rw [← hp,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change 2 * (p i * diff (i.val e) (i.val f)) = _
  unfold signPair
  cases i.val e <;> cases i.val f <;> norm_num [diff,shade] <;> ring

private theorem same_vertex (hn : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hs : SixCuts g) {D : Finset V} {A B : V → E}
    (hab : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    {p : EvenColors g → ℝ}
    (h : ∀ e f, e ≠ f → e ∉ star g none → f ∉ star g none →
        (∑ i, p i * signPair i.val e f) =
          -(∑ v ∈ D, ∑ i : EvenColors g, signPair i.val (A v) (B v) * signPair i.val e f) /
            (3 * (Fintype.card (EvenColors g) : ℝ)))
    {v : V} {e f : E} (he : e ∈ star g (some v)) (hf : f ∈ star g (some v)) (hef : e ≠ f) :
    (∑ i, p i * signPair i.val e f) =
      if v ∈ D then -(∑ i : EvenColors g, signPair i.val (A v) (B v) * signPair i.val e f) /
        (3 * (Fintype.card (EvenColors g) : ℝ)) else 0 := by
  obtain ⟨c,d,_,_,hcd,hc,hd,hi⟩ := interior_sign_pair hn hg hs he hf hef
  have hz (u : V) (huv : u ≠ v) :
      ∑ i : EvenColors g, signPair i.val (A u) (B u) * signPair i.val e f = 0 :=
    cross_pair_zero hn hg hs (show some u ≠ some v by simpa using huv) (hab u).2.2 hef
      (hab u).1 (hab u).2.1 he hf
  have h' := h c d hcd hc hd
  simp_rw [← hi] at h'
  rw [h']
  by_cases hv : v ∈ D
  · rw [if_pos hv,sum_eq_single_of_mem v hv fun u _ hu => hz u hu]
  · rw [if_neg hv,sum_eq_zero fun u hu => hz u (by rintro rfl; contradiction)]
    simp


/-- The two trees give a simultaneous bound on all partitions of the interior. -/
theorem nonpos_rank (hg : Quartic g) (o : V) {p : EvenColors g → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hpair : ∀ e f, e ≠ f → e ∉ star g none → f ∉ star g none →
        ∑ i, p i * signPair i.val e f ≤ 0) :
    RankBound (interior g o) (fun k : EvenColors g × Bool => color k.1.val k.2)
      (fun k => p k.1) (1/2) := by
  letI : Nonempty V := ⟨o⟩
  intro α _ h l he hl
  obtain ⟨F,hF,hc⟩ := interior_trees hg o
  have ht := trace_rank (x := fun i : EvenColors g => i.val) (c := 0)
    (f := Function.invFun h ∘ h) (l := fun m => Function.invFun (l m) ∘ l m)
    (interior_connected hg o) o (by decide : 1 < 2) hF (by simp) hc zero_le_one hp
    (fun e f hef h₁ h₂ => by
      rw [zero_mul]
      exact hpair e f hef (away_edge (o := o) fun eq => h₁ (congrArg _ eq))
        (away_edge (o := o) fun eq => h₂ (congrArg _ eq)))
    (fun m v => congrArg (Function.invFun (l m)) (hl m _ v Function.apply_invFun_apply))
    (fun i j e hx => congrArg (Function.invFun (l (i,j)))
      (he (i,j) e (mem_filter.mpr ⟨mem_univ _,hx⟩)))
  simp only [inv_card,hp1,sub_zero,one_mul,zero_add,Nat.cast_one,Nat.cast_ofNat] at ht
  rwa [mul_comm _ (1/2 : ℝ)]

#print axioms nonpos_rank

theorem two_mark_law (hn : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hs : SixCuts g) {R : Fin 4 → E} (hp : Function.Injective R)
    (hr : univ.image R = star g none) {D : Finset V} (hD : D.card ≤ 2)
    {A B : V → E} (hab : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v) :
    ∃ p : Fin 4 → EvenColors g → ℝ,
      (∀ s i, 0 ≤ p s i) ∧ (∀ s, ∑ i, p s i = 1) ∧
      (∀ s j, ∑ i, (if cutState (i.val ∘ R) = j then p s i else 0) =
        if s = j then 0 else 1 / 3) ∧
      (∀ s e f, e ≠ f → e ∉ star g none → f ∉ star g none →
        ∑ i, p s i * signPair i.val e f ≤ 0) ∧
      (∀ s, ∀ v ∈ D, sep (p s) Subtype.val (A v) (B v) = 2 / 3) ∧
      (∀ s v, ∀ e ∈ star g (some v), ∀ f ∈ star g (some v),
        sep (p s) Subtype.val e f ≤ 2 / 3) ∧
      (∀ s, ∀ v ∉ D, ∀ e ∈ star g (some v), ∀ f ∈ star g (some v), e ≠ f →
        sep (p s) Subtype.val e f = 1 / 2) := by
  letI : Nonempty (EvenColors g) := ⟨⟨fun _ => false,by intro; simp⟩⟩
  have hN : 0 < (Fintype.card (EvenColors g) : ℝ) := by positivity
  obtain ⟨p,hw,h1,hm,h⟩ := two_mark_weights hn hg hs hp hr hD hab
  refine ⟨p,hw,h1,hm,?_,?_,?_,?_⟩
  · intro s e f hef he hf
    rw [h s e f hef he hf]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sum_nonneg fun _ _ => nonneg_four hn hg hs _ _ _ _)) (by positivity)
  · intro s v hv
    have he := sep_sign (h1 s) (A v) (B v)
    have hu (i : EvenColors g) : signPair i.val (A v) (B v) * signPair i.val (A v) (B v) = 1 := by
      rcases signPair_cases i.val (A v) (B v) with h|h <;> simp [h]
    rw [same_vertex hn hg hs hab (h s) (hab v).1 (hab v).2.1 (hab v).2.2,if_pos hv] at he
    simp_rw [hu,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
    rw [show -(Fintype.card (EvenColors g) : ℝ) / (3 * Fintype.card (EvenColors g)) =
      -(1/3) by field_simp; ring] at he
    linarith only [he]
  · intro s v e he f hf
    by_cases hef : e = f
    · subst f
      norm_num [sep,rate,diff]
    have hu := sep_sign (h1 s) e f
    rw [same_vertex hn hg hs hab (h s) he hf hef] at hu
    split at hu
    · have hb : (∑ i : EvenColors g, signPair i.val (A v) (B v) * signPair i.val e f) ≤
          (Fintype.card (EvenColors g) : ℝ) := by
        apply le_trans (b := ∑ _i : EvenColors g, (1 : ℝ)) _ (by simp)
        refine sum_le_sum fun i _ => ?_
        rcases signPair_cases i.val (A v) (B v) with h|h <;>
          rcases signPair_cases i.val e f with h'|h' <;> norm_num [h,h']
      have hb' : -(1/3 : ℝ) ≤
          -(∑ i : EvenColors g, signPair i.val (A v) (B v) * signPair i.val e f) /
            (3 * (Fintype.card (EvenColors g) : ℝ)) := by
        apply (le_div_iff₀ (by positivity)).mpr
        linarith only [hb]
      linarith only [hu,hb']
    · linarith only [hu]
  · intro s v hv e he f hf hef
    have hu := sep_sign (h1 s) e f
    rw [same_vertex hn hg hs hab (h s) he hf hef,if_neg hv] at hu
    linarith only [hu]

#print axioms two_mark_law


/-- Omit the charges of any two vertices from the uniform estimate.
The same choice of vertices works for every contraction and every price level. -/
theorem two_mark_reply (hn : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hs : SixCuts g) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {C : Option V → (E → Bool) → ℝ} (hC : ∀ v, StarPrice (star g v) (C v))
    (h0 : C none = fun _ => 0) (o : V) {D : Finset V} (hD : D.card ≤ 2)
    {S : Finset E} {k b : ℕ} (hk : b < k)
    (hd : ∀ f : V → V, (∀ e ∈ S, f (interior g o e).1 = f (interior g o e).2) →
      k * ((univ.image f).card - 1) ≤
        b * (univ.filter fun e => f (interior g o e).1 ≠ f (interior g o e).2).card)
    {t : ℝ} (ht : StarPriceSum g
      (fun v => if v ∈ D.image some then fun _ => 0 else C v) t)
    (hle : 6 * (∑ d ∈ S, w d) + 6 * ((b : ℝ)/k) * fee (interior g o) w S + t / 4 ≤ ∑ d, w d) :
    PriceReply g none w C := by
  letI : Nonempty V := ⟨o⟩
  obtain ⟨R,hi,hr⟩ := number_star _ (hg.degree none)
  obtain ⟨A,B,hab,hmean⟩ := pair_charge_mean h0 hC ht
  obtain ⟨p,hp,h1,hm,hpair,hmk,hu,hhalf⟩ := two_mark_law hn hg hs hi hr hD hab
  obtain ⟨F,hf,hb⟩ := shared_connections (interior_connected hg o) (Nat.zero_lt_of_lt hk) hd
  obtain ⟨q,hq,hz,hfee,hcost⟩ := contract_fee (interior_connected hg o) hw S
  refine slice_price (o := o) hg hq hcost hC hi hr p hp h1 hm ?_
  intro s
  have htrace := trace_fee (x := fun i : EvenColors g => i.val) (c := 0)
    (interior_connected hg o) o hq hk hf (fun e => by rw [card_filter]; exact hb e)
    hz le_rfl (by norm_num) (hp s)
    (fun e d hed he hd' => by rw [zero_mul]; exact hpair s e d hed (away_edge he) (away_edge hd'))
  rw [h1,one_mul,zero_add,sub_zero,one_mul] at htrace
  have hsite := hmean (p s) (hp s) (h1 s) (hmk s) (hu s) (hhalf s)
  simp only [mul_add (p s _) (6 * _) _, sum_add_distrib]
  simp_rw [mul_left_comm (p s _) 6, ← Finset.mul_sum]
  linarith only [htrace,hle,hsite,mul_le_mul_of_nonneg_left hfee
    (show (0 : ℝ) ≤ 6 * (b/k) by positivity)]

#print axioms two_mark_reply

end
end RailBridge.Paired
