import UniformRank.SixSigns
import UniformRank.Root

/-!
# Two prescribed marks after root deletion

For each mark choose a comparison at the root. Change the weight on two root states.
The change has zero sum on each state. For an interior pair, the term with six signs
has mean zero by the choice of comparison.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

variable {R : Fin 4 → E} {a b : E}

omit [Fintype V] in
private theorem same_sign {s : Fin 4} (hp : Function.Injective R) (hr : univ.image R = star g none)
    {x : EvenColors g} (h : cutState (x.val ∘ R) = s) (j : Fin 3) :
    signPair x.val (R 0) (R j.succ) = signPair (pattern s) 0 j.succ := by
  obtain ⟨c,hc⟩ := state_flip (x.val ∘ R) (pattern s)
    (star_bits_even hp hr x) (pattern_even _) (h.trans (pattern_state s).symm)
  have hf (a b c : Bool) : shade a * shade b = shade (a ^^ c) * shade (b ^^ c) := by
    cases a <;> cases b <;> cases c <;> norm_num [shade]
  rw [signPair,signPair,← hc 0,← hc j.succ]
  exact hf _ _ _

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem signPair_cases (x : E → Bool) (e f : E) :
    signPair x e f = 1 ∨ signPair x e f = -1 := by
  cases he : x e <;> cases hf : x f <;> norm_num [signPair,shade,he,hf]

private def adjustment (R : Fin 4 → E) (a b : E) (j : Fin 3) (s : Fin 4)
    (x : E → Bool) : ℝ :=
  signPair x a b * (1 - signPair (pattern s) 0 j.succ * signPair x (R 0) (R j.succ))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem adjustment_le (R : Fin 4 → E) (a b : E) (j : Fin 3) (s : Fin 4)
    (x : E → Bool) : adjustment R a b j s x ≤ 2 := by
  rcases signPair_cases x a b with h|h <;> rcases signPair_cases x (R 0) (R j.succ) with k|k <;>
    rcases signPair_cases (pattern s) 0 j.succ with w|w <;> norm_num [adjustment,h,k,w]

omit [Fintype V] in
private theorem adjustment_off (hp : Function.Injective R) (hr : univ.image R = star g none)
    {i : EvenColors g} {s : Fin 4} (h : cutState (i.val ∘ R) = s) (j : Fin 3) :
    adjustment R a b j s i.val = 0 := by
  rw [adjustment,same_sign hp hr h]
  rcases signPair_cases (pattern s) 0 j.succ with u|u <;> simp [u]

private theorem state_sum (hg : Quartic g) (hs : SixCuts g) (hn : 4 ≤ Fintype.card (Option V))
    (hp : Function.Injective R) (hr : univ.image R = star g none) (t : Fin 4) :
    ∑ x : EvenColors g, (if cutState (x.val ∘ R) = t then (4 : ℝ) else 0) =
      (Fintype.card (EvenColors g) : ℝ) := by
  letI : Nonempty (EvenColors g) := ⟨⟨fun _ => false,by intro; simp⟩⟩
  have hN : (Fintype.card (EvenColors g) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := (slice_sign_law hg hs hn R hp hr t).1
  have hh := congrArg (fun y : ℝ => y * Fintype.card (EvenColors g)) h
  simpa only [Finset.sum_mul,ite_mul,zero_mul,div_mul_cancel₀ _ hN,one_mul] using hh

private theorem state_pair (hg : Quartic g) (hs : SixCuts g) (hn : 4 ≤ Fintype.card (Option V))
    (hp : Function.Injective R) (hr : univ.image R = star g none)
    (hab : a ≠ b) (ha : a ∉ star g none) (hb : b ∉ star g none) (t : Fin 4) :
    ∑ x : EvenColors g, (if cutState (x.val ∘ R) = t then signPair x.val a b else 0) = 0 := by
  letI : Nonempty (EvenColors g) := ⟨⟨fun _ => false,by intro; simp⟩⟩
  have hN : (4 / Fintype.card (EvenColors g) : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hN
  rw [mul_zero,mul_sum]
  have h := (slice_sign_law hg hs hn R hp hr t).2.1 _ _ hab ha hb
  simpa only [signPair,mul_ite,ite_mul,zero_mul,mul_zero] using h

private theorem state_adjustment (hg : Quartic g) (hs : SixCuts g)
    (hn : 4 ≤ Fintype.card (Option V)) (hp : Function.Injective R) (hr : univ.image R = star g none)
    (hab : a ≠ b) (ha : a ∉ star g none) (hb : b ∉ star g none) (j : Fin 3) (s t : Fin 4) :
    ∑ i : EvenColors g, (if cutState (i.val ∘ R) = t then adjustment R a b j s i.val else 0) = 0 := by
  let K := 1 - signPair (pattern s) 0 j.succ * signPair (pattern t) 0 j.succ
  have h := congrArg (fun y => y * K) (state_pair hg hs hn hp hr hab ha hb t)
  simp only [Finset.sum_mul,zero_mul] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro i _
  by_cases hi : cutState (i.val ∘ R) = t
  · rw [if_pos hi,if_pos hi,adjustment,same_sign hp hr hi]
  · simp [hi]


omit [Fintype V] in
private theorem adjustment_pair {j : Fin 3} (s : Fin 4) (e f : E)
    (h : ∑ i : EvenColors g,
        signPair i.val (R 0) (R j.succ) * signPair i.val a b * signPair i.val e f = 0) :
    ∑ i : EvenColors g, adjustment R a b j s i.val * signPair i.val e f =
      ∑ i : EvenColors g, signPair i.val a b * signPair i.val e f := by
  have eq (i : EvenColors g) : adjustment R a b j s i.val * signPair i.val e f =
      signPair i.val a b * signPair i.val e f - signPair (pattern s) 0 j.succ *
        (signPair i.val (R 0) (R j.succ) * signPair i.val a b * signPair i.val e f) := by
    unfold adjustment
    ring
  simp_rw [eq,sum_sub_distrib,← Finset.mul_sum,h,mul_zero,sub_zero]

private theorem omit_pair (hg : Quartic g) (hs : SixCuts g)
    (hn : 4 ≤ Fintype.card (Option V)) (hp : Function.Injective R) (hr : univ.image R = star g none)
    (hab : a ≠ b) (ha : a ∉ star g none) (hb : b ∉ star g none) (s : Fin 4) :
    ∑ i : EvenColors g,
      (if cutState (i.val ∘ R) = s then 0 else (4 : ℝ)) * signPair i.val a b = 0 := by
  have eq (i : EvenColors g) :
      (if cutState (i.val ∘ R) = s then 0 else (4 : ℝ)) * signPair i.val a b =
      4 * (signPair i.val a b - if cutState (i.val ∘ R) = s then signPair i.val a b else 0) := by
    split <;> simp
  have h : ∑ i : EvenColors g, signPair i.val a b = 0 := pair_sum_zero hg hab
  simp_rw [eq,← Finset.mul_sum,sum_sub_distrib,h,state_pair hg hs hn hp hr hab ha hb s]
  norm_num

private theorem adjustments (hn : 4 ≤ Fintype.card (Option V)) (hg : Quartic g) (hs : SixCuts g)
    (hp : Function.Injective R) (hr : univ.image R = star g none)
    {v : V} (ha : a ∈ star g (some v)) (hb : b ∈ star g (some v)) (hab : a ≠ b) :
    ∃ d : Fin 4 → EvenColors g → ℝ,
      (∀ s i, d s i ≤ 2) ∧ (∀ s i, cutState (i.val ∘ R) = s → d s i = 0) ∧
      (∀ s t, ∑ i, (if cutState (i.val ∘ R) = t then d s i else 0) = 0) ∧
      ∀ s e f, e ∉ star g none → f ∉ star g none →
        ∑ i, d s i * signPair i.val e f =
        ∑ i : EvenColors g, signPair i.val a b * signPair i.val e f := by
  obtain ⟨c,d,hc,hd,hcd,hc',hd',he⟩ := interior_sign_pair hn hg hs ha hb hab
  obtain ⟨j,hj⟩ := root_comparison hn hg hs hp hr hc hd hcd hc' hd'
  refine ⟨fun s i => adjustment R c d j s i.val,fun _ _ => adjustment_le _ _ _ _ _ _,
    fun _ _ hi => adjustment_off hp hr hi j,state_adjustment hg hs hn hp hr hcd hc' hd' j,?_⟩
  intro s e f he' hf'
  simp_rw [he]
  exact adjustment_pair s e f (hj e he' f hf')


/-- Two marks can share the mass left on the three allowed root states. -/
theorem two_mark_weights (hn : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hs : SixCuts g) (hp : Function.Injective R) (hr : univ.image R = star g none)
    {D : Finset V} (hD : D.card ≤ 2)
    {A B : V → E} (hab : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v) :
    ∃ p : Fin 4 → EvenColors g → ℝ,
      (∀ s i, 0 ≤ p s i) ∧ (∀ s, ∑ i, p s i = 1) ∧
      (∀ s j, ∑ i, (if cutState (i.val ∘ R) = j then p s i else 0) =
        if s = j then 0 else 1 / 3) ∧
      ∀ s e f, e ≠ f → e ∉ star g none → f ∉ star g none →
        (∑ i, p s i * signPair i.val e f) =
          -(∑ v ∈ D, ∑ i : EvenColors g, signPair i.val (A v) (B v) * signPair i.val e f) /
            (3 * (Fintype.card (EvenColors g) : ℝ)) := by
  letI : Nonempty (EvenColors g) := ⟨⟨fun _ => false,by intro; simp⟩⟩
  let N : ℝ := Fintype.card (EvenColors g)
  have hN : 0 < N := by unfold N; positivity
  choose d hd h0 ht hj using fun v =>
    adjustments hn hg hs hp hr (hab v).1 (hab v).2.1 (hab v).2.2
  let p (s : Fin 4) (i : EvenColors g) : ℝ :=
    ((if cutState (i.val ∘ R) = s then 0 else 4) - ∑ v ∈ D, d v s i) / (3 * N)
  have hm (s t : Fin 4) : ∑ i, (if cutState (i.val ∘ R) = t then p s i else 0) =
      if s = t then 0 else 1 / 3 := by
    have he (i : EvenColors g) : (if cutState (i.val ∘ R) = t then p s i else 0) =
        ((if s = t then 0 else if cutState (i.val ∘ R) = t then 4 else 0) -
          ∑ v ∈ D, if cutState (i.val ∘ R) = t then d v s i else 0) / (3 * N) := by
      by_cases h : cutState (i.val ∘ R) = t
      · by_cases h' : s = t
        · simp [p,h,h']
        · simp [p,h,h',Ne.symm h']
      · simp [h]
    simp_rw [he,← sum_div,sum_sub_distrib]
    rw [sum_comm (s := univ) (t := D)]
    simp_rw [ht,sum_const_zero,sub_zero]
    by_cases h : s = t
    · simp [h]
    · simp only [if_neg h,state_sum hg hs hn hp hr t]
      change N / (3 * N) = _
      field_simp
      ring
  refine ⟨p,?_,?_,hm,?_⟩
  · intro s i
    apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    split
    · next h => simp [fun v => h0 v s i h]
    · have ht := sum_le_sum (s := D) fun v _ => hd v s i
      rw [sum_const,nsmul_eq_mul] at ht
      linarith [show (D.card : ℝ) ≤ 2 by exact_mod_cast hD]
  · intro s
    have h := sum_congr (s₁ := univ) rfl fun t _ => hm s t
    rw [sum_comm] at h
    simp only [Finset.sum_ite_eq,mem_univ,ite_true] at h
    have hh (t : Fin 4) : (if s = t then 0 else (1:ℝ) / 3) =
        1/3 - if s = t then 1/3 else 0 := by split <;> norm_num
    simp_rw [hh,sum_sub_distrib,Finset.sum_ite_eq,mem_univ,ite_true] at h
    norm_num at h
    exact h
  · intro s e f hef he hf
    simp only [p,div_mul_eq_mul_div,← sum_div,sub_mul,sum_sub_distrib]
    rw [omit_pair hg hs hn hp hr hef he hf s,zero_sub]
    simp_rw [Finset.sum_mul]
    rw [sum_comm (s := univ) (t := D)]
    simp_rw [fun v => hj v s e f he hf]
    rfl

#print axioms two_mark_weights

end
end RailBridge.Paired
