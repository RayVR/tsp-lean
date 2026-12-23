import MarkedSwitches

/-!
# Averages on even edge labels

A finite sample of binary edge labels defines a linear functional.
A uniform choice after each sample preserves the finite representation.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}

abbrev BitState := ZMod 2 × ZMod 2

def state (a : Fin 4 → E) (x : E → ZMod 2) : BitState :=
  (x (a 0) + x (a 1), x (a 0) + x (a 2))

def Legal (g : E → Option V × Option V) (x : E → ZMod 2) : Prop :=
  ∀ v, ∑ e ∈ star g v, x e = 0

abbrev SampleMean (E : Type) := ((E → ZMod 2) → ℝ) →ₗ[ℝ] ℝ

def Samples (g : E → Option V × Option V) (L : SampleMean E) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (x : I → E → ZMod 2),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Legal g (x i)) ∧
    ∀ f, L f = ∑ i, w i * f (x i)

variable {L : SampleMean E} {x y : E → ZMod 2}

omit [DecidableEq E] [Fintype E] in
theorem state_add (a : Fin 4 → E) (x y : E → ZMod 2) :
    state a (x+y) = state a x + state a y := by
  simp [state, Prod.mk_add_mk, add_add_add_comm]

omit [DecidableEq E] in
theorem Legal.add (hx : Legal g x) (hy : Legal g y) : Legal g (x+y) :=
  fun v => by simp [sum_add_distrib, hx v, hy v]

theorem Switch.legal {d : V → ZMod 2} (hy : Switch p r d y)
    (hp : Orders g p) (hr : Ports g r) : Legal g y := by
  intro v
  cases v with
  | none => rw [← hr.2, sum_image hr.1.injOn]; exact sum_eq_zero (fun j _ => hy.1 j)
  | some v =>
    rw [← (hp v).2, sum_image (hp v).1.injOn, Fin.sum_univ_four, add_assoc _ _ (y (p v 3)),
      (hy.2 v).1, (hy.2 v).2, CharTwo.add_self_eq_zero]

variable [Fintype V]

theorem FixedPairs.legal (hy : FixedPairs p y) (hp : Orders g p) (hr : Ports g r) :
    Legal g y := by
  intro v
  cases v with
  | none => rw [← hr.2, sum_image hr.1.injOn]; exact hy.root_sum hp hr
  | some v =>
    rw [← (hp v).2, sum_image (hp v).1.injOn, Fin.sum_univ_four, (hy v).1,
      (hy v).2, CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]

omit [Fintype V] [DecidableEq E] in
theorem Samples.mono (h : Samples g L) {f t : (E → ZMod 2) → ℝ}
    (hf : ∀ x, Legal g x → f x ≤ t x) : L f ≤ L t := by
  obtain ⟨I,_,w,X,hw,_,hx,hl⟩ := h
  rw [hl, hl]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf _ (hx i)) (hw i)

omit [Fintype V] [DecidableEq E] in
theorem Samples.const (h : Samples g L) (a : ℝ) : L (fun _ => a) = a := by
  obtain ⟨I,_,w,X,_,hs,_,hl⟩ := h
  rw [hl, ← sum_mul, hs, one_mul]

omit [Fintype V] [DecidableEq E] in
theorem Samples.congr (h : Samples g L) {f t : (E → ZMod 2) → ℝ}
    (hf : ∀ x, Legal g x → f x = t x) : L f = L t :=
  le_antisymm (h.mono fun x hx => (hf x hx).le) (h.mono fun x hx => (hf x hx).ge)

omit [Fintype V] [DecidableEq E] in
/-- Each input label has the same number of outputs. -/
theorem Samples.draw (h : Samples g L) {k : ℕ} (hk : 0 < k)
    (T : (E → ZMod 2) → Fin k → E → ZMod 2)
    (ht : ∀ x, Legal g x → ∀ j, Legal g (T x j)) :
    ∃ M : SampleMean E, Samples g M ∧ ∀ f,
      (k : ℝ) * M f = L (fun x => ∑ j, f (T x j)) := by
  obtain ⟨I,_,w,X,hw,hs,hx,hl⟩ := h
  let v (a : I × Fin k) := w a.1 / (k : ℝ)
  let Y (a : I × Fin k) := T (X a.1) a.2
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  let M : SampleMean E :=
    { toFun := fun f => ∑ a, v a * f (Y a)
      map_add' := fun f t => by simp [mul_add,sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun a _ => mul_left_comm _ _ _ }
  refine ⟨M, ⟨I × Fin k, inferInstance,v,Y,fun a => div_nonneg (hw a.1) hp.le, ?_,
    fun a => ht _ (hx _) _, fun _ => rfl⟩, ?_⟩
  · rw [Fintype.sum_prod_type]
    simpa [v, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne'] using hs
  intro f
  rw [hl]
  change (k : ℝ) * ∑ a, v a * f (Y a) = _
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by
    dsimp [v,Y]
    field_simp

#print axioms Samples.draw

end
end RailBridge.Paired

/-!
# Local tests for the four root distributions

The two coordinates record changes of color from edge zero to edges one and two.
Their sum tests the last pair. The zero state is the only monochrome state.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}
    {L M : SampleMean E} {s : BitState}

def flag (b : ZMod 2) : ℝ := if b = 0 then 0 else 1

def apart (a : Fin 4 → E) (x : E → ZMod 2) : ℝ := flag (state a x).1

def otherPair (a : Fin 4 → E) (b : Bool) (x : E → ZMod 2) : ℝ :=
  flag ((state a x).2 + if b then (state a x).1 else 0)

def hit (a : Fin 4 → E) (s : BitState) (x : E → ZMod 2) : ℝ :=
  if state a x = s then 1 else 0

def RootTarget (r : Fin 4 → E) (s : BitState) (L : SampleMean E) : Prop :=
  ∀ a, L (hit r a) = if a = s then 0 else 1/3

def MarkTarget (p : V → Fin 4 → E) (L : SampleMean E) : Prop :=
  ∀ v, L (apart (p v)) = 2/3

def LocalBound (a : Fin 4 → E) (L : SampleMean E) (u : ℝ) : Prop :=
  (∀ b, L (otherPair a b) ≤ 2/3) ∧ L (hit a 0) ≤ u

/-- Each internal edge differs from each root contact with probability at least one sixth. -/
def PortSeparation (g : E → Option V × Option V) (r : Fin 4 → E) (L : SampleMean E) : Prop :=
  ∀ e ∉ star g none, ∀ j, 1/6 ≤ L (fun x => flag (x e + x (r j)))

def LocalLaw (g : E → Option V × Option V) (p : V → Fin 4 → E) (r : Fin 4 → E)
    (s : BitState) : Prop :=
  ∃ (L : SampleMean E) (D : Finset V), Samples g L ∧ RootTarget r s L ∧ MarkTarget p L ∧
    PortSeparation g r L ∧ D.card ≤ 2 ∧ ∀ v, LocalBound (p v) L (if v ∈ D then 1/3 else 2/9)

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem switch_state {y : E → ZMod 2} {d : V → ZMod 2}
    (hy : Switch p r d y) (v : V) :
    state (p v) y = (d v, gapBit p y v) := Prod.ext (hy.2 v).1 rfl

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem fixed_state {y : E → ZMod 2} (hy : FixedPairs p y) (v : V) :
    state (p v) y = (0, gapBit p y v) := by
  simp [state,gapBit,(hy v).1,CharTwo.add_self_eq_zero]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem root_zero {y : E → ZMod 2} (hy : ∀ j, y (r j) = 0) : state r y = 0 := by
  exact Prod.ext (by simp [state,hy]) (by simp [state,hy])

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem RootTarget.transfer (h : RootTarget r s L)
    (ht : ∀ f : BitState → ℝ, M (fun x => f (state r x)) = L (fun x => f (state r x))) :
    RootTarget r s M := by
  intro a
  exact (ht (fun b => if b = a then 1 else 0)).trans (h a)

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem LocalBound.transfer {a : Fin 4 → E} {u : ℝ} (h : LocalBound a L u)
    (ht : ∀ f : BitState → ℝ, M (fun x => f (state a x)) = L (fun x => f (state a x))) :
    LocalBound a M u := by
  constructor
  · intro b
    exact (ht (fun q => flag (q.2 + if b then q.1 else 0))).trans_le (h.1 b)
  · exact (ht (fun q => if q = 0 then 1 else 0)).trans_le h.2

omit [DecidableEq E] in
theorem Samples.keep {k : ℕ} (h : Samples g L) (hk : 0 < k)
    {T : (E → ZMod 2) → Fin k → E → ZMod 2}
    (hM : ∀ f, (k : ℝ) * M f = L (fun x => ∑ j, f (T x j)))
    (f : (E → ZMod 2) → ℝ) (hf : ∀ x, Legal g x → ∀ j, f (T x j) = f x) :
    M f = L f := by
  apply mul_left_cancel₀ (show (k : ℝ) ≠ 0 by positivity)
  rw [hM, ← smul_eq_mul, ← map_smul]
  exact h.congr fun x hx => by simp [hf x hx,nsmul_eq_mul]

omit [DecidableEq E] in
theorem Samples.keep_state {k : ℕ} (h : Samples g L) (hk : 0 < k)
    {T : (E → ZMod 2) → Fin k → E → ZMod 2}
    (hM : ∀ f, (k : ℝ) * M f = L (fun x => ∑ j, f (T x j)))
    {a : Fin 4 → E} (ha : ∀ x, Legal g x → ∀ j, state a (T x j) = state a x)
    (f : BitState → ℝ) : M (fun x => f (state a x)) = L (fun x => f (state a x)) :=
  h.keep hk hM _ fun x hx j => congrArg f (ha x hx j)

omit [DecidableEq E] in
theorem Samples.upper (h : Samples g L) {k : ℕ}
    {T : (E → ZMod 2) → Fin k → E → ZMod 2}
    (hM : ∀ f, (k : ℝ) * M f = L (fun x => ∑ j, f (T x j)))
    (f t : (E → ZMod 2) → ℝ) (hf : ∀ x, Legal g x → ∑ j, f (T x j) ≤ t x) :
    (k : ℝ) * M f ≤ L t := (hM f).trans_le (h.mono hf)

end
end RailBridge.Paired

/-!
# Change the marked pair at one vertex

Select a switch that changes the marked parity at one vertex only.
One of the other two pairs has the same parity before and after this switch.
Use that pair as the new mark.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E} {v : V}
    {y : E → ZMod 2}

def turn (b : Bool) : Equiv.Perm (Fin 4) := Equiv.swap 1 (if b then 3 else 2)

def remark (p : V → Fin 4 → E) (v : V) (b : Bool) : V → Fin 4 → E :=
  Function.update p v (p v ∘ turn b)

theorem Orders.remark_at (hp : Orders g p) (v : V) (b : Bool) :
    Orders g (remark p v b) := by
  intro u
  by_cases huv : u = v
  · subst u
    simp only [remark, Function.update_self]
    refine ⟨(hp v).1.comp (turn b).injective, ?_⟩
    rw [← image_image, show univ.image (turn b) = univ from
      eq_univ_of_forall fun i => mem_image.mpr ⟨(turn b).symm i,mem_univ _,Equiv.apply_symm_apply _ _⟩, (hp v).2]
  · simpa [remark, huv] using hp u

omit [Fintype E] [DecidableEq E] in
theorem quiet_more (hv : Locked p r v) (hy : Switch p r (Pi.single v 1) y) :
    {z | Quiet p r z} ⊂ {z | Quiet (remark p v (decide (gapBit p y v = 1))) r z} := by
  constructor
  · intro z hz
    change Quiet p r z at hz
    refine ⟨fun u => ?_,hz.2⟩
    by_cases hu : u = v
    · subst u
      have ht := hv z hz
      rw [gapBit, ← CharTwo.sub_eq_add, sub_eq_zero] at ht
      obtain ⟨h1,h2⟩ := hz.1 v
      cases hb : decide (gapBit p y v = 1) <;>
        simp [remark, turn, Equiv.swap_apply_def, ← h1,h2,ht]
    · simpa [remark,hu] using hz.1 u
  intro hh
  have hq : Quiet (remark p v (decide (gapBit p y v = 1))) r y := by
    refine ⟨fun u => ?_,hy.1⟩
    obtain ⟨h1,h2⟩ := hy.2 u
    by_cases hu : u = v
    · subst u
      simp only [Pi.single_eq_same] at h1 h2
      have hl : ∀ a b c d : ZMod 2, a+b=1 → c+d=1 →
          (if a+c=1 then a=d ∧ b=c else a=c ∧ b=d) := by decide
      have h := hl _ _ _ _ h1 h2
      by_cases h0 : y (p v 0) + y (p v 2) = 1
      · rw [if_pos h0] at h
        simp only [gapBit, h0, decide_true, decide_false]
        simp [remark, turn, Equiv.swap_apply_def, h.1, h.2]
      · rw [if_neg h0] at h
        simp only [gapBit, h0, decide_true, decide_false]
        simp [remark, turn, Equiv.swap_apply_def, h.1, h.2]
    · rw [Pi.single_eq_of_ne hu, ← CharTwo.sub_eq_add, sub_eq_zero] at h1 h2
      simp [remark,hu,h1,h2]
  have hfalse : Quiet p r y := hh hq
  have he := (hy.2 v).1
  rw [(hfalse.1 v).1, CharTwo.add_self_eq_zero, Pi.single_eq_same] at he
  exact zero_ne_one he

theorem apart_remark (hp : Orders g p) {x : E → ZMod 2} (hx : Legal g x)
    (v : V) (b : Bool) : apart (remark p v b v) x = otherPair (p v) b x := by
  have hs := hx (some v)
  rw [← (hp v).2, sum_image (hp v).1.injOn, Fin.sum_univ_four] at hs
  cases b
  · simp [apart,remark,turn,Equiv.swap_apply_def,otherPair,state]
  · have h : ∀ a b c d : ZMod 2, a+b+c+d=0 → a+d=a+c+(a+b) := by decide
    simpa [apart,remark,turn,Equiv.swap_apply_def,otherPair,state] using
      congrArg flag (h _ _ _ _ hs)

#print axioms quiet_more

end
end RailBridge.Paired

/-!
# Random choice of the parity at one vertex

For each sample select a target bit. Two outcomes give bit one and one gives bit zero.
Add a specified binary switch when the current bit differs from the target bit.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {E : Type}

def change (a : Fin 4 → E) (y x : E → ZMod 2) (j : Fin 3) : E → ZMod 2 :=
  if (state a x).1 = (if j = 0 then 0 else 1) then x else x+y

theorem change_sum (a : Fin 4 → E) (y x : E → ZMod 2) (f : (E → ZMod 2) → ℝ) :
    (∑ j, f (change a y x j)) =
      if (state a x).1 = 0 then f x + 2*f (x+y) else 2*f x + f (x+y) := by
  simp only [Fin.sum_univ_three, change]
  generalize (state a x).1 = v
  fin_cases v <;> norm_num [show (2 : Fin 3) ≠ 0 by decide] <;> ring

theorem change_bound (a : Fin 4 → E) (y x : E → ZMod 2) (f : (E → ZMod 2) → ℝ)
    (h : 0 ≤ f x) (h' : 0 ≤ f (x+y)) :
    (∑ j, f (change a y x j)) ≤ 2*(f x + f (x+y)) := by
  rw [change_sum]
  split <;> linarith

theorem change_apart (a : Fin 4 → E) (y x : E → ZMod 2) (h : (state a y).1 = 1) :
    (∑ j, apart a (change a y x j)) = 2 := by
  rw [change_sum]
  simp only [apart, state_add, Prod.fst_add, h]
  generalize (state a x).1 = t
  fin_cases t <;> norm_num [flag, CharTwo.add_self_eq_zero]

theorem otherPair_add (a : Fin 4 → E) (b : Bool) (y x : E → ZMod 2) :
    otherPair a b (x+y) =
      if otherPair a b y = 0 then otherPair a b x else 1 - otherPair a b x := by
  have hs : ∀ i j : ZMod 2, flag (i+j) = if flag j = 0 then flag i else 1 - flag i := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [flag, CharTwo.add_self_eq_zero]
  cases b <;> simp only [otherPair,state_add,Prod.fst_add,Prod.snd_add, Bool.false_eq_true, ↓reduceIte,
    add_zero]
  · exact hs _ _
  · rw [add_add_add_comm]
    exact hs _ _

theorem hit_pair (a : Fin 4 → E) (x y : E → ZMod 2) (h : state a y ≠ 0) :
    (state a y).1 = 0 → hit a 0 x + hit a 0 (x+y) ≤ 1 - apart a x := by
  intro hy
  simp only [hit,state_add,apart]
  generalize state a x = X at *
  generalize state a y = Y at *
  obtain ⟨u,v⟩ := X
  obtain ⟨s,t⟩ := Y
  change s = 0 at hy
  subst s
  fin_cases u <;> fin_cases v <;> fin_cases t <;>
    norm_num [flag,Prod.mk_add_mk,Prod.ext_iff,CharTwo.add_self_eq_zero] at *

theorem hit_pivot (a : Fin 4 → E) (x y : E → ZMod 2) (h : (state a y).1 = 1) :
    (∑ j, hit a 0 (change a y x j)) = 1 - otherPair a (decide ((state a y).2 = 1)) x := by
  rw [change_sum]
  simp only [hit,otherPair,state_add]
  generalize state a x = X at *
  generalize state a y = Y at *
  obtain ⟨u,v⟩ := X
  obtain ⟨s,t⟩ := Y
  change s = 1 at h
  subst s
  fin_cases u <;> fin_cases v <;> fin_cases t <;> norm_num [flag,Prod.mk_add_mk,Prod.ext_iff,CharTwo.add_self_eq_zero]

end
end RailBridge.Paired

/-!
# The first mark after a switch at one vertex

The switch preserves the parity of each other mark.
A pair that changes with the switch has separation probability at most two thirds.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}
    {L M : SampleMean E} {s : BitState} {y : E → ZMod 2} {v : V}

omit [DecidableEq E] in
theorem PortSeparation.change (hl : Samples g L) {a : Fin 4 → E} (hs : PortSeparation g r L)
    (he : ∀ f, ((3 : ℕ) : ℝ) * M f = L (fun x => ∑ j, f (change a y x j))) :
    PortSeparation g r M := by
  intro e h j
  let f (x : E → ZMod 2) := flag (x e + x (r j))
  have flip (x : E → ZMod 2) : f (x+y) = flag (x e + x (r j) + (y e + y (r j))) :=
    congrArg flag (add_add_add_comm _ _ _ _)
  by_cases h0 : y e + y (r j) = 0
  · refine (hs e h j).trans_eq (hl.keep (by decide) he f ?_).symm
    intro x _ k
    unfold Paired.change
    generalize (if k = 0 then (0 : ZMod 2) else 1) = d
    split
    · rfl
    · rw [flip,h0,add_zero]
  have hpos : L (fun _ => 1) ≤ L (fun x => ∑ k, f (Paired.change a y x k)) := by
    refine hl.mono fun x _ => ?_
    rw [change_sum,flip]
    by_cases hx : x e + x (r j) = 0
    · simp [f,flag,hx,h0]
      split <;> norm_num
    · simp only [f, flag, if_neg hx]
      split_ifs <;> norm_num
  rw [hl.const,← he] at hpos
  norm_num at hpos
  change 1/6 ≤ M f
  linarith

omit [DecidableEq E] in
theorem other_change (hl : Samples g L) {a : Fin 4 → E}
    (he : ∀ f, ((3 : ℕ) : ℝ) * M f = L (fun x => ∑ j, f (change a y x j))) (b : Fin 4 → E)
    (i : Bool) (h : otherPair b i y = 0 → L (otherPair b i) ≤ 2/3) :
    M (otherPair b i) ≤ 2/3 := by
  by_cases h0 : otherPair b i y = 0
  · refine (hl.keep (by decide) he _ ?_).trans_le (h h0)
    intro x _ j
    unfold change
    generalize (if j = 0 then (0 : ZMod 2) else 1) = d
    split
    · rfl
    · simp [otherPair_add, h0]
  have hu : ((3 : ℕ) : ℝ) * M (otherPair b i) ≤ L (fun _ => 2) := by
    refine hl.upper he _ _ fun x _ => ?_
    refine (change_bound _ _ _ _ ?_ ?_).trans ?_
    · unfold otherPair flag; split_ifs <;> norm_num
    · unfold otherPair flag; split_ifs <;> norm_num
    rw [otherPair_add, if_neg h0]
    linarith
  rw [hl.const] at hu
  norm_num at hu
  linarith

omit [DecidableEq E] in
theorem other_flat (hl : Samples g L) {a b : Fin 4 → E}
    (he : ∀ f, ((3 : ℕ) : ℝ) * M f = L (fun x => ∑ j, f (change a y x j)))
    (hb : (state b y).1 = 0) (hn : state b y ≠ 0) (ha : L (apart b) = 2/3) :
    M (hit b 0) ≤ 2/9 := by
  have h : ((3 : ℕ) : ℝ) * M (hit b 0) ≤ L ((fun _ => (2:ℝ)) - (2:ℝ) • apart b) := by
    refine hl.upper he _ _ fun x _ => ?_
    refine (change_bound _ _ _ _ ?_ ?_).trans ?_
    · unfold hit; split <;> norm_num
    · unfold hit; split <;> norm_num
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [hit_pair b x y hn hb]
  rw [map_sub, map_smul, smul_eq_mul, hl.const, ha] at h
  norm_num at h
  linarith

theorem LocalLaw.restore (hp : Orders g p) (hr : Ports g r)
    (hy : Switch p r (Pi.single v 1) y)
    (hh : LocalLaw g (remark p v (decide (gapBit p y v = 1))) r s) :
    LocalLaw g p r s := by
  let b := decide (gapBit p y v = 1)
  obtain ⟨L,D,hl,ht,hp',hsep,hd,hk⟩ := hh
  obtain ⟨M,hm,he⟩ := hl.draw (k := 3) (by decide) (change (p v) y) (fun x hx j => by
    unfold change
    generalize (if j = 0 then (0 : ZMod 2) else 1) = d
    split
    · exact hx
    · exact hx.add (hy.legal hp hr))
  have hv : (state (p v) y).1 = 1 := by rw [switch_state hy, Pi.single_eq_same]
  have hstable : L (otherPair (p v) b) = 2/3 :=
    (hl.congr fun x hx => (apart_remark hp hx v b).symm).trans (hp' v)
  have hdeg (u : V) (hu : u ≠ v) : (state (p u) y).1 = 0 := by
    rw [switch_state hy, Pi.single_eq_of_ne hu]
  have hold (u : V) (hu : u ≠ v) : L (apart (p u)) = 2/3 := by
    simpa [remark,hu] using hp' u
  refine ⟨M,D,hm,ht.transfer (hl.keep_state (by decide) he ?_),?_,hsep.change hl he,hd,fun u => ?_⟩
  · intro x _ j
    unfold change
    generalize (if j = 0 then (0 : ZMod 2) else 1) = d
    split <;> simp [state_add,root_zero hy.1]
  · intro u
    by_cases hu : u = v
    · subst u
      have h := he (apart (p v))
      simp_rw [fun x => change_apart (p v) y x hv,hl.const] at h
      norm_num at h
      linarith
    refine (hl.keep (by decide) he _ ?_).trans (hold _ hu)
    intro x _ j
    unfold change
    generalize (if j = 0 then (0 : ZMod 2) else 1) = d
    split <;> simp [apart,state_add,hdeg u hu]
  by_cases hu : u = v
  · subst u
    constructor
    · intro i
      refine other_change hl he _ _ fun hi => ?_
      have hi' : i = b := by
        simp only [otherPair,flag,switch_state hy, Pi.single_eq_same] at hi
        dsimp [b]
        generalize gapBit p y v = t at *
        cases i <;> fin_cases t <;> simp_all [CharTwo.add_self_eq_zero]
      rw [hi',hstable]
    · have h : ((3 : ℕ) : ℝ) * M (hit (p v) 0) =
          L ((fun _ => (1:ℝ)) - otherPair (p v) b) := by
        rw [he]
        refine hl.congr fun x _ => ?_
        rw [hit_pivot _ x y hv]
        rfl
      rw [map_sub,hl.const,hstable] at h
      norm_num at h
      split <;> linarith
  have hk' : LocalBound (p u) L (if u ∈ D then 1/3 else 2/9) := by
    simpa [remark,hu] using hk u
  by_cases hn : state (p u) y = 0
  · refine hk'.transfer (hl.keep_state (by decide) he ?_)
    intro x _ j
    unfold change
    generalize (if j = 0 then (0 : ZMod 2) else 1) = d
    split <;> simp [state_add,hn]
  refine ⟨fun i => other_change hl he _ _ (fun _ => hk'.1 i),
    (other_flat hl he (hdeg u hu) hn (hold u hu)).trans ?_⟩
  split <;> norm_num

#print axioms LocalLaw.restore

end
end RailBridge.Paired
