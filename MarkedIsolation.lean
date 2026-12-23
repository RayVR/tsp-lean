import MarkedInitial

/-!
# From binary labels to even color classes

A state gives two opposite color patterns at four ordered edges.
The first two edges are the marked pair.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}

omit [DecidableEq V] [Fintype E] in
theorem order_marks (S : Finset E) (h : S.card = 4)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    ∃ e : Fin 4 → E, Function.Injective e ∧ univ.image e = S ∧ e 0 = a ∧ e 1 = b := by
  obtain ⟨e,hi,he⟩ := number_star S h
  rw [← he] at ha hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  let t := Equiv.swap 0 i
  have h0 : t 0 = i := Equiv.swap_apply_left _ _
  have hn : 0 ≠ t.symm j := fun hh => hne (congrArg e (h0.symm.trans
    ((congrArg t hh).trans (t.apply_symm_apply _))))
  let u := (Equiv.swap 1 (t.symm j)).trans t
  refine ⟨e ∘ u,hi.comp u.injective,?_,?_,?_⟩
  · rw [← image_image, show univ.image u = univ from eq_univ_of_forall fun i =>
      mem_image.mpr ⟨u.symm i, mem_univ _, u.apply_symm_apply _⟩,he]
  · simp only [u,Function.comp_apply,Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 4) ≠ 1 by decide) hn,h0]
  · simp [u]

def paintBit (x : E → ZMod 2) (e : E) : Bool := decide (x e = 1)

def stateBits : Fin 4 → BitState := ![(0,0),(0,1),(1,0),(1,1)]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem state_bits (a : Fin 4 → E) (x : E → ZMod 2) (s : Fin 4) :
    cutState (paintBit x ∘ a) = s ↔ state a x = stateBits s := by
  have h : ∀ i j k : ZMod 2, ∀ s : Fin 4,
      (if decide (i = 1) = decide (j = 1) then
        if decide (i = 1) = decide (k = 1) then (0 : Fin 4) else 1
       else if decide (i = 1) = decide (k = 1) then 2 else 3) = s ↔
      (i+j,i+k) = stateBits s := by decide
  exact h _ _ _ _

omit [DecidableEq E] in
theorem Legal.paintBit {x : E → ZMod 2} (hx : Legal g x) :
    Parity g (paintBit x) := by
  intro v
  rw [even_iff_two_dvd, ← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_sum]
  refine Eq.trans ?_ (hx v)
  refine sum_congr rfl fun e _ => ?_
  simp only [Paired.paintBit]
  generalize x e = i
  exact (show ∀ i : ZMod 2, ((decide (i = 1)).toNat : ZMod 2) = i by decide) i

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem diff_bit (x : E → ZMod 2) (a b : E) :
    diff (paintBit x a) (paintBit x b) = flag (x a + x b) := by
  have ht : ∀ i j : ZMod 2, decide (i = 1) = decide (j = 1) ↔ i+j = 0 := by decide
  simp [diff,flag,paintBit,ht]

theorem pair_bound (hp : Orders g p) {L : SampleMean E} (h : Samples g L)
    {v : V} {t : ℝ} (hm : MarkTarget p L) (hb : LocalBound (p v) L t)
    {e f : E} (he : e ∈ star g (some v)) (hf : f ∈ star g (some v)) :
    L (fun x => flag (x e + x f)) ≤ 2/3 := by
  rw [← (hp v).2] at he hf
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  have hh : ∀ i j : Fin 4, ∃ a b : ZMod 2, ∀ x y z w : ZMod 2, x+y+z+w = 0 →
      ![x,y,z,w] i + ![x,y,z,w] j = a*(x+y)+b*(x+z) := by decide
  obtain ⟨a,b,hab⟩ := hh i j
  have hx : L (fun x => flag (x (p v i) + x (p v j))) =
      L (fun x => flag (a*(state (p v) x).1+b*(state (p v) x).2)) := by
    apply h.congr
    intro x hl
    have he := hl (some v)
    rw [← (hp v).2,sum_image (hp v).1.injOn,Fin.sum_univ_four] at he
    have hu := hab _ _ _ _ he
    rw [show ![x (p v 0),x (p v 1),x (p v 2),x (p v 3)] = x ∘ p v by
      funext k; fin_cases k <;> rfl] at hu
    exact congrArg flag hu
  rw [hx]
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl
  · simp only [zero_mul,zero_add,h.const]
    norm_num [flag]
  · have hh := hb.1 false
    unfold otherPair at hh
    simpa using hh
  · simpa [apart] using (hm v).le
  · have hh := hb.1 true
    unfold otherPair at hh
    simpa [add_comm] using hh

theorem mono_hit {v : V} (hp : Orders g p) (x : E → ZMod 2) (hl : Legal g x) :
    (∀ e ∈ star g (some v), paintBit x e = paintBit x (p v 0)) ↔ state (p v) x = 0 := by
  have he := hl (some v)
  rw [← (hp v).2,sum_image (hp v).1.injOn,Fin.sum_univ_four] at he
  have hh : ∀ i j k l : ZMod 2, i+j+k+l = 0 →
      ((∀ t : Fin 4, decide (![i,j,k,l] t = 1) = decide (i = 1)) ↔ (i+j,i+k) = (0,0)) := by decide
  simp only [← (hp v).2,forall_mem_image,mem_univ,forall_const]
  have hu := hh _ _ _ _ he
  rw [show ![x (p v 0),x (p v 1),x (p v 2),x (p v 3)] = x ∘ p v by
      funext k; fin_cases k <;> rfl] at hu
  exact hu

end
end RailBridge.Paired

/-!
# The contribution of isolated vertices

The distribution meets the root and mark conditions for all choices of pairs.
At all but two nonroot vertices, the probability of a monochrome star is at most two ninths.
No bound on components with two or more vertices follows from this calculation.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}

/-- Count monochrome stars away from the root.
The mean is at most two ninths of the full graph order. -/
theorem local_response (hg : Quartic g) (hl : ∀ b, (g b).1 ≠ (g b).2)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1) (hc : SixCuts g)
    {A B : V → E} (h : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (hr : Ports g r) (s : Fin 4) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (x : I → E → Bool) (D : Finset V),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Parity g (x i)) ∧
      (∀ v, sep w x (A v) (B v) = 2/3) ∧
      (∀ v, ∀ d ∈ star g (some v), ∀ f ∈ star g (some v), sep w x d f ≤ 2/3) ∧
      (∀ k, (∑ i, if cutState (x i ∘ r) = k then w i else 0) = omitState s k) ∧
      (∀ e ∉ star g none, ∀ j, 1/6 ≤ sep w x e (r j)) ∧
      D.card ≤ 2 ∧
      (∀ v, (∑ i, if ∀ e ∈ star g (some v), x i e = x i (A v) then w i else 0) ≤
        if v ∈ D then 1/3 else 2/9) ∧
      (∑ v, ∑ i, if ∀ e ∈ star g (some v), x i e = x i (A v) then w i else 0) ≤
        2 * (Fintype.card V + 1 : ℝ) / 9 := by
  choose q hi he ha hb using fun v =>
    order_marks _ (hg.degree (some v)) (h v).1 (h v).2.1 (h v).2.2
  have hp : Orders g q := fun v => ⟨hi v,he v⟩
  obtain ⟨L,D,hL,ht,hm,hsep,hD,hu⟩ := atomic_local hr hg hl hs hc hp (stateBits s)
  have hpair := fun v d hd f hf => pair_bound hp hL hm (hu v) (e := d) (f := f) hd hf
  obtain ⟨I,hI,w,y,hw,hw1,hy,hmean⟩ := hL
  let x : I → E → Bool := fun i => paintBit (y i)
  have hd (d f) : sep w x d f = L (fun z => flag (z d + z f)) := by
    simp only [hmean,sep,rate,x,diff_bit]
  have hmono (v) : (∑ i, if ∀ e ∈ star g (some v), x i e = x i (A v) then w i else 0) ≤
      if v ∈ D then 1/3 else 2/9 := by
    refine le_trans ?_ (hu v).2
    rw [hmean,← ha v]
    refine sum_le_sum fun i _ => ?_
    simp only [x,mono_hit hp _ (hy i),hit,mul_ite,mul_one,mul_zero,le_refl]
  refine ⟨I,hI,w,x,D,hw,hw1,fun i => (hy i).paintBit,fun v => ?_,
    fun v d hd' f hf => (hd _ _).trans_le (hpair v d hd' f hf),fun k => ?_,
    fun e hne j => (hsep e hne j).trans_eq (hd _ _).symm,hD,hmono,?_⟩
  · rw [hd,← ha v,← hb v]
    exact hm v
  · have hh := ht (stateBits k)
    have hi : Function.Injective stateBits := by unfold Function.Injective; decide
    unfold hit at hh
    rw [hmean] at hh
    simpa only [omitState,x,hit,hi.eq_iff,state_bits,mul_ite,mul_one,mul_zero,
      eq_comm (a := s)] using hh
  · refine le_trans (sum_le_sum fun v _ => hmono v) ?_
    have hd' : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
    have ht' (v) : (if v ∈ D then (1:ℝ)/3 else 2/9) =
        2/9 + (if v ∈ D then (1:ℝ)/9 else 0) := by split <;> norm_num
    simp_rw [ht']
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    linarith

#print axioms local_response

end
end RailBridge.Paired
