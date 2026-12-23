import MarkedChanges

/-!
# Exchange colors along pairs with the same label

Keep the colors on a specified event. Use a fair exchange elsewhere.
The probability of that event controls the two other separations.
Its intersection with equal marked colors controls the monochrome probability.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → Option V × Option V}
    {p : V → Fin 4 → E} {r : Fin 4 → E} {y : E → ZMod 2}
    {L M : SampleMean E}

def exchange (u : (E → ZMod 2) → Bool) (y x : E → ZMod 2) (j : Fin 2) : E → ZMod 2 :=
  if u x ∨ j = 0 then x else x+y

def massOf (u : (E → ZMod 2) → Bool) (x : E → ZMod 2) : ℝ := if u x then 1 else 0

def overlap (u : (E → ZMod 2) → Bool) (a : Fin 4 → E) (x : E → ZMod 2) : ℝ :=
  if u x then 1 - apart a x else 0

variable {u : (E → ZMod 2) → Bool}

omit [Fintype E] in
theorem exchange_sum (x : E → ZMod 2) (f : (E → ZMod 2) → ℝ) :
    ∑ j, f (exchange u y x j) = f x + (if u x then f x else f (x+y)) := by
  cases h : u x <;> simp [Fin.sum_univ_two,exchange,h,two_mul]

omit [Fintype E] in
theorem exchange_other (x : E → ZMod 2) {a : Fin 4 → E}
    (hy : state a y = (0,1)) (b : Bool) :
    (∑ j, otherPair a b (exchange u y x j)) ≤ 1 + massOf u x := by
  rw [exchange_sum]
  have h : otherPair a b y ≠ 0 := by cases b <;> simp [otherPair,hy,flag]
  cases hu : u x
  · simp [otherPair_add,h,massOf,hu]
  · have hl : otherPair a b x ≤ 1 := by unfold otherPair flag; split_ifs <;> norm_num
    simp only [massOf,hu,if_true]
    linarith

omit [Fintype E] in
theorem exchange_mono (x : E → ZMod 2) {a : Fin 4 → E} (hy : state a y = (0,1)) :
    (∑ j, hit a 0 (exchange u y x j)) ≤ (1 - apart a x) + overlap u a x := by
  rw [exchange_sum]
  cases hu : u x
  · have hn : state a y ≠ 0 := by rw [hy]; decide
    simpa [overlap,hu] using hit_pair a x y hn (by rw [hy])
  · have hl : hit a 0 x ≤ 1 - apart a x := by
      by_cases he : state a x = 0
      · simp [hit, apart, flag, he]
      · simp [hit, apart, flag, he]
        split <;> norm_num
    simpa [overlap,hu] using add_le_add hl hl

theorem PortSeparation.exchange (hl : Samples g L) (hs : PortSeparation g r L)
    (he : ∀ f, ((2 : ℕ) : ℝ) * M f = L (fun x => ∑ j, f (exchange u y x j)))
    (hu : L (massOf u) ≤ 1/3) : PortSeparation g r M := by
  intro e h j
  let f (x : E → ZMod 2) := flag (x e + x (r j))
  have flip (x : E → ZMod 2) : f (x+y) = flag (x e + x (r j) + (y e + y (r j))) :=
    congrArg flag (add_add_add_comm _ _ _ _)
  by_cases h0 : y e + y (r j) = 0
  · refine (hs e h j).trans_eq (hl.keep (by decide) he f ?_).symm
    intro x _ k
    unfold Paired.exchange
    split
    · rfl
    · rw [flip,h0,add_zero]
  have hpos : L ((fun _ => (1:ℝ)) - massOf u) ≤
      L (fun x => ∑ k, f (Paired.exchange u y x k)) := by
    refine hl.mono fun x _ => ?_
    rw [Pi.sub_apply,exchange_sum]
    cases hu' : u x
    · simp only [massOf,hu',Bool.false_eq_true,↓reduceIte,sub_zero,flip]
      by_cases hx : x e + x (r j) = 0
      · simp [f,flag,hx,h0]
      · simp only [f,flag,if_neg hx]
        split <;> norm_num
    · simp [massOf,hu',f,flag]
      split <;> norm_num
  rw [map_sub,hl.const,← he] at hpos
  norm_num at hpos
  change 1/6 ≤ M f
  linarith

theorem exchange_bound (hl : Samples g L)
    (he : ∀ f, ((2 : ℕ) : ℝ) * M f = L (fun x => ∑ j, f (exchange u y x j)))
    {a : Fin 4 → E} (ha : L (apart a) = 2/3) (hy : state a y = (0,1))
    (hu : L (massOf u) ≤ 1/3) {b : ℝ}
    (hv : 1/3 + L (overlap u a) ≤ 2*b) : LocalBound a M b := by
  constructor
  · intro c
    have h := hl.upper he (otherPair a c) ((fun _ => (1:ℝ)) + massOf u)
      (fun x _ => exchange_other x hy c)
    rw [map_add,hl.const] at h
    norm_num at h
    linarith
  · have h := hl.upper he (hit a 0) (((fun _ => (1:ℝ)) - apart a) + overlap u a)
      (fun x _ => exchange_mono x hy)
    rw [map_add,map_sub,hl.const,ha] at h
    norm_num at h
    linarith

theorem exchange_marks (hl : Samples g L)
    (he : ∀ f, ((2 : ℕ) : ℝ) * M f = L (fun x => ∑ j, f (exchange u y x j)))
    (hy : FixedPairs p y) (hm : MarkTarget p L) : MarkTarget p M := by
  intro v
  refine (hl.keep (by decide) he _ ?_).trans (hm v)
  intro x _ j
  unfold exchange
  split <;> simp [apart,state_add,fixed_state hy]

theorem exchange_none (hl : Samples g L)
    (he : ∀ f, ((2 : ℕ) : ℝ) * M f = L (fun x => ∑ j, f (exchange u y x j)))
    {a : Fin 4 → E} (hy : state a y = 0) (f : BitState → ℝ) :
    M (fun x => f (state a x)) = L (fun x => f (state a x)) := by
  refine hl.keep_state (by decide) he ?_ f
  intro x _ j
  unfold exchange
  split <;> simp [state_add,hy]

#print axioms exchange_bound

end
end RailBridge.Paired

/-!
# Free exchanges away from the root

A vertex is free if a switch preserves all marked parities and all root edges
but exchanges the other two separations there.
Use each such switch with probability one half.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}
    {L : SampleMean E} {s : BitState} {y : E → ZMod 2}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem bit_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by fin_cases t <;> first | exact .inl rfl | exact .inr rfl

theorem free_exchange (hp : Orders g p) (hr : Ports g r)
    (hl : Samples g L) (hm : MarkTarget p L) (ht : RootTarget r s L)
    (hs : PortSeparation g r L) (hy : Quiet p r y) :
    ∃ M : SampleMean E, Samples g M ∧ MarkTarget p M ∧ RootTarget r s M ∧
      PortSeparation g r M ∧ ∀ v, (gapBit p y v = 1 → LocalBound (p v) M (1/6)) ∧
      ∀ b, 1/6 ≤ b → LocalBound (p v) L b → LocalBound (p v) M b := by
  let u : (E → ZMod 2) → Bool := fun _ => false
  obtain ⟨M,hM,he⟩ := hl.draw (k := 2) (by decide) (exchange u y) (fun x hx j => by
    unfold exchange
    split
    · exact hx
    · exact hx.add (hy.1.legal hp hr))
  refine ⟨M,hM,exchange_marks hl he hy.1 hm,
    ht.transfer (exchange_none hl he (root_zero hy.2)),hs.exchange hl he ?_,fun v => ?_⟩
  · rw [show massOf u = 0 from funext (fun _ => rfl),map_zero]; norm_num
  have hgood (hv : gapBit p y v = 1) : LocalBound (p v) M (1/6) := by
    refine exchange_bound hl he (hm v) (by rw [fixed_state hy.1,hv]) ?_ ?_
    · rw [show massOf u = 0 from funext (fun _ => rfl),map_zero]; norm_num
    · rw [show overlap u (p v) = 0 from funext (fun _ => rfl),map_zero]
      norm_num
  refine ⟨hgood, fun b hb hh => ?_⟩
  rcases bit_cases (gapBit p y v) with hv | hv
  · exact hh.transfer (exchange_none hl he (by rw [fixed_state hy.1,hv]; rfl))
  exact ⟨(hgood hv).1,(hgood hv).2.trans hb⟩

omit [Fintype V] [DecidableEq E] [Fintype E] in
theorem LocalBound.mono {a : Fin 4 → E} {t u : ℝ} (h : LocalBound a L t) (hle : t ≤ u) :
    LocalBound a L u := ⟨h.1,h.2.trans hle⟩

/-- A bound at the locked vertices suffices. -/
theorem free_vertices (hp : Orders g p) (hr : Ports g r)
    (hl : Samples g L) (hm : MarkTarget p L) (ht : RootTarget r s L)
    (hs : PortSeparation g r L) (D : Finset V) (hd : D.card ≤ 2)
    (h : ∀ v, Locked p r v → LocalBound (p v) L (if v ∈ D then 1/3 else 2/9)) :
    LocalLaw g p r s := by
  classical
  let b (v : V) : ℝ := if v ∈ D then 1/3 else 2/9
  have hb (v : V) : 1/6 ≤ b v := by unfold b; split <;> norm_num
  have hstep (S : Finset V) : ∃ M : SampleMean E, Samples g M ∧ MarkTarget p M ∧
      RootTarget r s M ∧ PortSeparation g r M ∧ ∀ v, v ∈ S ∨ Locked p r v → LocalBound (p v) M (b v) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨L,hl,hm,ht,hs,fun v hv => h v (hv.resolve_left (by simp))⟩
    | @insert v T _ ih =>
      obtain ⟨M,hM,hpM,hrM,hsM,hbM⟩ := ih
      by_cases hv : Locked p r v
      · refine ⟨M,hM,hpM,hrM,hsM,fun w hw => hbM w ?_⟩
        rw [mem_insert] at hw
        rcases hw with (rfl|hw)|hw
        · exact Or.inr hv
        · exact Or.inl hw
        · exact Or.inr hw
      unfold Locked at hv
      push_neg at hv
      obtain ⟨z,hz,hv⟩ := hv
      obtain ⟨N,hN,hpN,hrN,hsN,hbN⟩ := free_exchange hp hr hM hpM hrM hsM hz
      refine ⟨N,hN,hpN,hrN,hsN,fun w hw => ?_⟩
      rw [mem_insert] at hw
      by_cases hwv : w = v
      · subst w
        exact ((hbN v).1 ((bit_cases _).resolve_left hv)).mono (hb _)
      exact (hbN w).2 _ (hb w) (hbM w (hw.imp_left (fun h => h.resolve_left hwv)))
  obtain ⟨M,hM,hpM,hrM,hsM,hdM⟩ := hstep univ
  exact ⟨M,D,hM,hrM,hpM,hsM,hd,fun v => hdM v (Or.inl (mem_univ _))⟩

#print axioms free_vertices

end
end RailBridge.Paired

/-!
# Exchange two of the three allowed root states

Addition of a nonzero state exchanges two pairs of states.
Keep the pair that contains the omitted state fixed.
A fair exchange of the other two states preserves the root law.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → Option V × Option V}
    {r : Fin 4 → E} {y : E → ZMod 2} {L M : SampleMean E} {s d : BitState}

def hold (r : Fin 4 → E) (s d : BitState) (x : E → ZMod 2) : Bool :=
  decide (state r x = s ∨ state r x = s+d)

omit [Fintype E] in
theorem state_twice (a b : BitState) : a+b+b = a := by
  rw [add_assoc]
  have h : b+b=0 := Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
  rw [h,add_zero]

omit [Fintype E] in
theorem exchange_root_sum (r : Fin 4 → E) (s d a : BitState) (x y : E → ZMod 2)
    (hy : state r y = d) :
    (∑ j, hit r a (exchange (hold r s d) y x j)) =
    hit r a x + hit r (if a = s ∨ a = s+d then a else a+d) x := by
  rw [exchange_sum]
  have he : state r (x+y) = a ↔ state r x = a+d := by
    rw [state_add,hy]
    exact ⟨fun h => by rw [← h,state_twice],fun h => by rw [h,state_twice]⟩
  have ht : a+d=s ↔ a=s+d := by
    exact ⟨fun h => by rw [← h,state_twice],fun h => by rw [h,state_twice]⟩
  unfold hold hit
  simp only [decide_eq_true_eq,he]
  by_cases h : a=s ∨ a=s+d
  · rw [if_pos h]
    by_cases hv : state r x=s ∨ state r x=s+d
    · rw [if_pos hv]
    have h1 : state r x ≠ a := fun he => hv (he.symm ▸ h)
    have h2 : state r x ≠ a+d := by
      rintro hh
      apply hv
      rw [hh]
      rcases h with h|h
      · exact .inr (by rw [h])
      · exact .inl (ht.mpr h)
    simp [h1,h2]
  rw [if_neg h]
  by_cases hv : state r x=s ∨ state r x=s+d
  · have h1 : state r x ≠ a := fun he => h (he ▸ hv)
    have h2 : state r x ≠ a+d := by
      intro hh
      rw [hh] at hv
      exact h (hv.elim (fun hl => .inr (ht.mp hl))
        (fun hr => .inl (add_right_cancel hr)))
    simp [h1,h2]
  rw [if_neg hv]

theorem RootTarget.exchange (hl : Samples g L) (ht : RootTarget r s L)
    (he : ∀ f, ((2 : ℕ) : ℝ) * M f =
      L (fun x => ∑ j, f (exchange (hold r s (state r y)) y x j))) :
    RootTarget r s M := by
  intro a
  let d := state r y
  let t := if a=s ∨ a=s+d then a else a+d
  have hs : t=s ↔ a=s := by
    unfold t
    split
    · rfl
    next h =>
      have h1 : a ≠ s := fun h' => h (.inl h')
      have h2 : a+d ≠ s := fun h' => h (.inr (by rw [← h',state_twice]))
      simp [h1,h2]
  have hh : ((2 : ℕ) : ℝ) * M (hit r a) = L (hit r a + hit r t) := by
    rw [he]
    exact hl.congr fun x _ => exchange_root_sum r s d a x y rfl
  rw [map_add,ht,ht] at hh
  simp only [hs, Nat.cast_ofNat] at hh
  linarith

omit [Fintype E] in
theorem RootTarget.held (ht : RootTarget r s L) (hd : d ≠ 0) :
    L (massOf (hold r s d)) = 1/3 := by
  have hne : s ≠ s+d := fun h => hd (add_left_cancel ((add_zero s).trans h)).symm
  have h : massOf (hold r s d) = hit r s + hit r (s+d) := by
    funext x
    simp only [massOf,hold,hit,Pi.add_apply,decide_eq_true_eq]
    by_cases ha : state r x = s
    · simp [ha,hne]
    · simp [ha]
  rw [h,map_add,ht,ht,if_pos rfl,if_neg hne.symm,zero_add]

#print axioms RootTarget.exchange

end
end RailBridge.Paired
