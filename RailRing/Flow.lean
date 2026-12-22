import RingFlow

/-!
# Binary flow on a ring

A lap specifies one bit at each column. A slot sends the bit to the next column.
If no lap has positive weight on all its arcs, the support is a single cycle of two laps.
In this situation the two states at each column have equal weight.
-/

namespace RailRing
open Finset
noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Flow (n : ℕ) := Fin n → Bool → Bool → ℝ

variable {n : ℕ} [NeZero n]

structure Balanced (w : Flow n) (m : ℝ) : Prop where
  nonneg : ∀ i a b, 0 ≤ w i a b
  slot : ∀ i, ∑ a, ∑ b, w i a b = m
  state : ∀ i b, ∑ a, w i a b = ∑ a, w (i+1) b a

def lap (u : Word n) : Flow n :=
  fun i a b => if u i = a ∧ u (i+1) = b then 1 else 0

def step (f : Word n) (i : Fin n) (a : Bool) : Bool := a ^^ f i

/-- Use each of the two arcs in the slot matching with weight one. -/
def pair (f : Word n) : Flow n :=
  fun i a b => if step f i a = b then 1 else 0

def Closed (w : Flow n) : Prop :=
  ∀ u : Word n, ¬ (∀ i, 0 < w i (u i) (u (i+1)))

/-- A two-lap pattern excludes all one-lap tours. -/
def Twisted (f : Word n) : Prop := Closed (pair f)

theorem lap_balanced (u : Word n) : Balanced (lap u) 1 where
  nonneg := by intros; unfold lap; split <;> norm_num
  slot := by intro i; simp [lap, ite_and, ← ite_sum_zero]
  state := by intro i a; simp [lap, ite_and, ← ite_sum_zero]

omit [NeZero n] in
theorem pair_pos (f : Word n) (i : Fin n) (a b : Bool) :
    0 < pair f i a b ↔ step f i a = b := by
  unfold pair
  split <;> simp_all

theorem pair_balanced (f : Word n) : Balanced (pair f) 2 where
  nonneg := by intros; unfold pair; split <;> norm_num
  slot := by intro i; simp [pair]
  state := by
    intro i b
    have aux (x : Bool) : ∑ a : Bool, (if (a ^^ x) = b then (1:ℝ) else 0) = 1 := by
      cases b <;> cases x <;> simp [Fintype.sum_bool]
    rw [show (∑ a, pair f i a b) = 1 from aux (f i)]
    simp [pair]

variable {w : Flow n} {m : ℝ}

/-- Open the ring at a specified positive arc. All other slots follow the support. -/
private theorem open_arc (hw : Balanced w m) (i : Fin n) (a b : Bool)
    (hp : 0 < w i a b) :
    ∃ u v : Word n, u i = a ∧ v i = b ∧
      (∀ j, j+1 ≠ i → v j = u (j+1)) ∧ ∀ j, 0 < w j (u j) (v j) := by
  have hm : 0 < m := by
    rw [← hw.slot i]
    exact hp.trans_le ((single_le_sum (f := w i a) (fun t _ => hw.nonneg i a t)
      (mem_univ b)).trans (single_le_sum
        (f := fun s => ∑ t, w i s t)
        (fun s _ => sum_nonneg fun t _ => hw.nonneg i s t) (mem_univ a)))
  let z : Flow n := fun j s t => w j s t / m
  let c : Flow n := fun j s t => if j = i then
    (if s = a then (if t = b then -1 else 0) else 0) else 0
  have hu : ∑ s, ∑ t, z i s t = 1 := by
    simp only [z, div_eq_mul_inv, ← sum_mul, hw.slot i, mul_inv_cancel₀ hm.ne']
  have hs : ∀ j t, j+1 ≠ i → (∑ s, z j s t) = ∑ s, z (j+1) t s := by
    intro j t _
    simp only [z, div_eq_mul_inv, ← sum_mul, hw.state]
  obtain ⟨u, v, hmatch, hsupp, hcost⟩ := PrismBarrier.ring_flow_support i z c
    (fun j s t => div_nonneg (hw.nonneg j s t) hm.le) hu hs
  have hneg : ∑ j, ∑ s, ∑ t, z j s t * c j s t < 0 := by
    simp [c, mul_ite, ← ite_sum_zero, z, div_pos hp hm]
  have h := hcost.trans_lt hneg
  simp [c] at h
  have heq : u i = a ∧ v i = b := by
    by_cases h1 : u i = a <;> by_cases h2 : v i = b <;> simp_all only
      [h1, h2, if_true, if_false, lt_self_iff_false, and_self]
  refine ⟨u,v,heq.1,heq.2,hmatch,fun j => ?_⟩
  exact (div_pos_iff_of_pos_right hm).mp (hsupp j)

private theorem arc_at_break (hw : Balanced w m) (hblock : Closed w)
    {i : Fin n} {a b : Bool} (hp : 0 < w i a b) :
    (0 < ∑ t, w i (!a) t) ∧ w i (!a) b = 0 ∧
      ∃ u : Word n, u i = !a ∧ u (i+1) = b ∧
        ∀ j, j ≠ i → 0 < w j (u j) (u (j+1)) := by
  obtain ⟨s,t,_,htb,hmatch,hs⟩ := open_arc hw i a b hp
  let u : Word n := fun j => t (j-1)
  have hn (j : Fin n) : u (j+1) = t j := by simp [u]
  have hother (j : Fin n) (hj : j ≠ i) : 0 < w j (u j) (u (j+1)) := by
    have he : u j = s j := by
      simpa [u] using hmatch (j-1) (by simpa using hj)
    rw [he, hn]
    exact hs j
  have hzero : w i (u i) b = 0 := by
    symm
    refine (hw.nonneg i (u i) b).eq_or_lt.resolve_right fun he => hblock u ?_
    intro j
    by_cases hij : j = i
    · subst j
      rw [hn, htb]
      exact he
    · exact hother j hij
  have hbit : u i = !a := by
    have hne : u i ≠ a := by intro h; rw [h] at hzero; exact hp.ne' hzero
    exact Bool.eq_not_of_ne hne
  rw [← hbit]
  refine ⟨?_, hzero, u, rfl, (hn _).trans htb, hother⟩
  have hinter := hw.state (i-1) (u i)
  rw [sub_add_cancel] at hinter
  rw [← hinter]
  exact (hs (i-1)).trans_le (single_le_sum
    (f := fun a => w (i-1) a (u i))
    (fun a _ => hw.nonneg _ a _) (mem_univ (s (i-1))))

theorem Closed.matchings (hb : Closed w) (hw : Balanced w m) (hm : 0 < m) :
    ∃ f : Word n, Twisted f ∧ ∀ i a, w i a (!step f i a) = 0 := by
  have hrow (i : Fin n) (a : Bool) : ∃ b, 0 < w i a b := by
    have hex : ∃ s, ∃ b, 0 < w i s b := by
      by_contra h
      exact not_le.mpr hm <| (hw.slot i).symm.le.trans <| sum_nonpos
        fun s _ => sum_nonpos fun b _ => le_of_not_gt fun hp => h ⟨s,b,hp⟩
    obtain ⟨s,b,hp⟩ := hex
    by_cases h : a = s
    · exact ⟨b,h.symm ▸ hp⟩
    have he : a = !s := Bool.eq_not_of_ne h
    rw [he]
    by_contra h'
    exact not_le.mpr (arc_at_break hw hb hp).1 <| sum_nonpos fun k _ =>
      le_of_not_gt fun ht => h' ⟨k,ht⟩
  choose f hf using fun i => hrow i false
  have h1 (i : Fin n) : 0 < w i true (!(f i)) := by
    obtain ⟨b,hb'⟩ := hrow i true
    have hne : b ≠ f i := by
      intro h
      rw [h] at hb'
      exact hb'.ne' (arc_at_break hw hb (hf i)).2.1
    rwa [Bool.eq_not_of_ne hne] at hb'
  have hpos (i : Fin n) (a : Bool) : 0 < w i a (step f i a) := by
    cases a
    · simpa [step] using hf i
    · simpa [step] using h1 i
  refine ⟨f, ?_, ?_⟩
  · intro u h
    apply hb u
    intro i
    have he : step f i (u i) = u (i+1) := (pair_pos _ _ _ _).mp (h i)
    exact he ▸ hpos i (u i)
  · intro i a
    simpa [step] using (arc_at_break hw hb (hpos i (!a))).2.1

/-- For each excluded arc there is a lap that uses it and follows the pattern elsewhere. -/
theorem Twisted.change {f : Word n} (hf : Twisted f) (i : Fin n) (a : Bool) :
    ∃ u : Word n, u i = a ∧ u (i+1) = !step f i a ∧
      ∀ j, j ≠ i → step f j (u j) = u (j+1) := by
  have hp : 0 < pair f i (!a) (step f i (!a)) := by simp [pair]
  obtain ⟨u,ha,hb,h⟩ := (arc_at_break (pair_balanced f) hf hp).2.2
  exact ⟨u,by simpa using ha,by simpa [step] using hb,
    fun j hj => (pair_pos _ _ _ _).mp (h j hj)⟩

omit [NeZero n] in
private theorem two_states (p : Bool → ℝ) (a : Bool) :
    ∑ t, p t = p a + p (!a) := by
  cases a <;> simp [Fintype.sum_bool, add_comm]

variable {f : Word n}

/-- Conservation on the two-lap cycle forces equal weights at its two states. -/
theorem Twisted.equal_rows (hf : Twisted f) (hw : Balanced w m)
    (h0 : ∀ i a, w i a (!step f i a) = 0) (i : Fin n) (a : Bool) :
    (∑ b, w i a b) = m / 2 := by
  let r := fun j s => ∑ t, w j s t
  have hstep (j : Fin n) (s : Bool) : r (j+1) (step f j s) = r j s := by
    dsimp only [r]
    rw [← hw.state, two_states (fun x => w j x (step f j s)) s,
      two_states (w j s) (step f j s), h0]
    have h' : w j (!s) (step f j s) = 0 := by simpa [step] using h0 j (!s)
    rw [h']
  obtain ⟨u,hu,hv,hj⟩ := hf.change i a
  let d (j : Fin n) := r (j+1) (u (j+1)) - r j (u j)
  have hsum : ∑ j, d j = 0 := by
    dsimp [d]
    rw [sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight 1) (fun j => r j (u j))
  rw [sum_eq_single_of_mem i (mem_univ i)] at hsum
  · dsimp only [d] at hsum
    rw [hu,hv,sub_eq_zero] at hsum
    have htotal : (∑ s, r (i+1) s) = m := hw.slot _
    rw [two_states _ (step f i a), hstep, hsum] at htotal
    change r i a = _
    linarith
  · intro j _ hji
    dsimp only [d]
    rw [← hj j hji, hstep, sub_self]

theorem Twisted.on_arc (hf : Twisted f) (hw : Balanced w m)
    (h0 : ∀ i a, w i a (!step f i a) = 0) (i : Fin n) (a : Bool) :
    w i a (step f i a) = m / 2 := by
  have h := hf.equal_rows hw h0 i a
  rwa [two_states _ (step f i a), h0, add_zero] at h

theorem Closed.rows (hb : Closed w) (hw : Balanced w m)
    (i : Fin n) (a : Bool) : (∑ b, w i a b) = m / 2 := by
  by_cases hm : 0 < m
  · obtain ⟨g,hg,h0⟩ := hb.matchings hw hm
    exact hg.equal_rows hw h0 i a
  · have ht := hw.slot i
    rw [two_states _ a] at ht
    linarith [sum_nonneg (s := univ) (fun b _ => hw.nonneg i a b),
      sum_nonneg (s := univ) (fun b _ => hw.nonneg i (!a) b)]

#print axioms Twisted.change
#print axioms Closed.matchings
#print axioms Closed.rows

end
end RailRing
