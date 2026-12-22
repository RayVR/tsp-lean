import ParityCharacter

/-!
# Contact loads at the ends of a unit path

The exterior edges retain their indices when the contacts at the first tip move to the last tip.
Distinct indices can have the same pair of ends. A row records a connected even spanning walk.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

structure Row {V E : Type} [Fintype E] (g : E → V × V) (h : E → ℕ) : Prop where
  even : ∀ f : V → ZMod 2, ∑ e, (h e : ZMod 2) * (f (g e).1 + f (g e).2) = 0
  conn : ∀ f : V → Bool, (∀ e, 0 < h e → f (g e).1 = f (g e).2) → ∀ v w, f v = f w

/-- Direct the exterior contacts to the path. The links from the new city have their own indices. -/
structure Site (V E : Type) (n : ℕ) where
  pos : 0 < n
  p : Fin (n+1) ↪ V
  u : V
  g : E → V × V
  off : ∀ i, u ≠ p i
  left : ∀ e i, (g e).1 ≠ p i
  right : ∀ e i, (g e).2 = p i → i = 0 ∨ i = Fin.last n

variable {V E : Type} {n : ℕ} (S : Site V E n)

def Site.a := S.p 0
def Site.b := S.p (Fin.last n)

theorem Site.ne : S.a ≠ S.b := fun h => by
  have he : (0 : Fin (n+1)) = Fin.last n := S.p.injective h
  have := S.pos
  have ev := congrArg Fin.val he
  simp only [Fin.val_zero, Fin.val_last] at ev
  omega

def Site.step (i : Fin n) : V × V := (S.p i.castSucc, S.p i.succ)

def pack {X Y Z A : Type} (x : X → A) (y : Y → A) (z : Z → A) : X ⊕ Y ⊕ Z → A :=
  Sum.elim x (Sum.elim y z)

def Site.back : E ⊕ Fin n ⊕ Bool → V × V :=
  pack S.g S.step (fun t => (S.u, if t then S.a else S.b))

variable [DecidableEq V]

def Site.move (e : E) : V × V :=
  ((S.g e).1, if (S.g e).2 = S.a then S.b else (S.g e).2)

def Site.front : E ⊕ Fin n ⊕ Unit → V × V :=
  pack S.move S.step (fun _ => (S.u, S.a))

section
variable [Fintype E]

def Site.mass {R : Type} [AddCommMonoid R] (h : E → R) (v : V) : R :=
  ∑ e, if (S.g e).2 = v then h e else 0

theorem Site.mass_eq_zero {h : E → ℕ} {v : V} (hz : S.mass h v = 0) (e : E)
    (he : 0 < h e) : (S.g e).2 ≠ v := by
  intro hv
  have hl := single_le_sum (s := univ) (f := fun j => if (S.g j).2 = v then h j else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ e)
  change (if (S.g e).2 = v then h e else 0) ≤ S.mass h v at hl
  rw [if_pos hv,hz] at hl
  exact (not_le_of_gt he) hl

end

/-- The first part of the path can have its own value. -/
def Site.paint {R : Type} (i : Fin n) (x y : R) (f : V → R) (v : V) : R :=
  if ∃ j, v = S.p j ∧ j.val ≤ i.val then x
  else if ∃ j, v = S.p j then y else f v

theorem Site.paint_path {R : Type} (i : Fin n) (x y : R) (f : V → R) (j : Fin (n+1)) :
    S.paint i x y f (S.p j) = if j.val ≤ i.val then x else y := by
  simp [paint, S.p.injective.eq_iff]

theorem Site.paint_off {R : Type} (i : Fin n) (x y : R) (f : V → R) {v : V}
    (h : ∀ j, v ≠ S.p j) : S.paint i x y f v = f v := by
  simp [paint, h]

theorem Site.paint_a {R : Type} (i : Fin n) (x y : R) (f : V → R) :
    S.paint i x y f S.a = x := by simp [a, paint_path]

theorem Site.paint_b {R : Type} (i : Fin n) (x y : R) (f : V → R) :
    S.paint i x y f S.b = y := by simp [b, paint_path, not_le_of_gt i.isLt]

theorem Site.paint_step {R : Type} (i : Fin n) (x y : R) (f : V → R)
    {j : Fin n} (hj : j ≠ i) :
    S.paint i x y f (S.step j).1 = S.paint i x y f (S.step j).2 := by
  simp only [step,paint_path,Fin.coe_castSucc,Fin.val_succ]
  split <;> split <;> first | rfl | omega

omit [DecidableEq V] in
theorem Site.end_cases (e : E) : (S.g e).2 = S.a ∨ (S.g e).2 = S.b ∨
    ∀ j, (S.g e).2 ≠ S.p j := by
  by_cases h : ∃ j, (S.g e).2 = S.p j
  · obtain ⟨j,hj⟩ := h
    rcases S.right e j hj with rfl|rfl
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr (not_exists.mp h))

end
end RailFold

/-!
## Connectivity with a gap

Identify two cities when each Boolean label constant on the retained edges agrees there.
At a gap, equal tip labels give a constant label. Thus the component of the new city
contains one or two tips.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {h : E → ℕ} {d : Fin n → ℕ} {m : ℕ}

def Base (S : Site V E n) (h : E → ℕ) (d : Fin n → ℕ) (f : V → Bool) : Prop :=
  (∀ e, 0 < h e → f (S.g e).1 = f (S.g e).2) ∧
  (∀ i, 0 < d i → f (S.step i).1 = f (S.step i).2)

variable (H : Row S.front (pack h d (fun _ => m)))

include H in
theorem front_conn (f : V → Bool)
    (he : ∀ e, 0 < h e → f (S.move e).1 = f (S.move e).2)
    (hd : ∀ j, 0 < d j → f (S.step j).1 = f (S.step j).2)
    (hu : 0 < m → f S.u = f S.a) : ∀ v w, f v = f w := by
  apply H.conn
  rintro (e|j|z)
  · exact he e
  · exact hd j
  · exact hu

omit [DecidableEq V] [Fintype E] in
theorem path_agrees {f : V → Bool} (hd : ∀ i, f (S.step i).1 = f (S.step i).2) :
    f S.a = f S.b := by
  have ht (i : Fin (n+1)) : f S.a = f (S.p i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi => exact hi.trans (hd i)
  exact ht (Fin.last n)

include H in
theorem back_conn {f : V → Bool} (hf : Base S h d f) (hab : f S.a = f S.b)
    (hu : 0 < m → f S.u = f S.a) : ∀ v w, f v = f w := by
  refine front_conn H f (fun e he => ?_) hf.2 hu
  simp only [Site.move, hf.1 e he]
  split
  · rename_i hv
    rw [hv,hab]
  · rfl

variable {i : Fin n} (hi : d i = 0)

include H hi in
theorem gap_pos : 0 < m := by
  by_contra! hz
  let t := S.paint i true false (fun _ => false)
  have hh : ∀ v w, t v = t w := by
    refine front_conn H t (fun e _ => ?_) (fun j hj => ?_) (by omega)
    · dsimp only [Site.move,t]
      rw [S.paint_off _ _ _ _ (S.left e)]
      rcases S.end_cases e with ha | hb | ho
      · simp [ha,Site.paint_b]
      · simp [hb,Ne.symm S.ne,Site.paint_b]
      · rw [if_neg (show (S.g e).2 ≠ S.a from ho 0), S.paint_off _ _ _ _ ho]
    · exact S.paint_step _ _ _ _ (by rintro rfl; omega)
  have := hh S.a S.b
  simp [t,Site.paint_a,Site.paint_b] at this

include H hi in
theorem gap_equal {f : V → Bool} (hf : Base S h d f) (hab : f S.a = f S.b) :
    ∀ v w, f v = f w := by
  let t := S.paint i (f S.u) (f S.b) f
  have hh : ∀ v w, t v = t w := by
    refine front_conn H t (fun e he => ?_) (fun j hj => ?_) (fun _ => ?_)
    · dsimp only [Site.move,t]
      rw [S.paint_off _ _ _ _ (S.left e),hf.1 e he]
      rcases S.end_cases e with ha | hb | ho
      · simp [ha,Site.paint_b,hab]
      · simp [hb,Ne.symm S.ne,Site.paint_b]
      · rw [if_neg (show (S.g e).2 ≠ S.a from ho 0), S.paint_off _ _ _ _ ho]
    · exact S.paint_step _ _ _ _ (by rintro rfl; omega)
    · exact (S.paint_off _ _ _ _ S.off).trans (S.paint_a _ _ _ _).symm
  refine back_conn H hf hab (fun _ => ?_)
  have eq := hh S.u S.b
  dsimp only [t] at eq
  rw [S.paint_off _ _ _ _ S.off,S.paint_b] at eq
  exact eq.trans hab.symm

/- A tip carries contact weight in the component that contains the new city. -/
include H hi in
theorem gap_anchor :
    (0 < S.mass h S.a ∧ ∀ f, Base S h d f → f S.u = f S.a) ∨
    (0 < S.mass h S.b ∧ ∀ f, Base S h d f → f S.u = f S.b) := by
  have relate (f : V → Bool)
      (he : ∀ e, 0 < h e → f (S.g e).1 = f (S.g e).2) (z : Bool)
      (ha : 0 < S.mass h S.a → f S.a = z)
      (hb : 0 < S.mass h S.b → f S.b = z) : f S.u = z := by
    let t := S.paint i z z f
    have ht : Base S h d t := by
      constructor
      · intro e he'
        dsimp only [t]
        rw [S.paint_off _ _ _ _ (S.left e), he e he']
        rcases S.end_cases e with ea | eb | eo
        · rw [ea,S.paint_a]
          exact ha (Nat.pos_of_ne_zero fun hz => S.mass_eq_zero hz e he' ea)
        · rw [eb,S.paint_b]
          exact hb (Nat.pos_of_ne_zero fun hz => S.mass_eq_zero hz e he' eb)
        · rw [S.paint_off _ _ _ _ eo]
      · intro j _
        simp [t,Site.step,Site.paint_path]
    have hc := gap_equal H hi ht (by simp [t,Site.paint_a,Site.paint_b]) S.u S.b
    simpa only [t,S.paint_off _ _ _ _ S.off,S.paint_b] using hc
  by_cases ha : 0 < S.mass h S.a
  · by_cases hb : 0 < S.mass h S.b
    · by_cases hc : ∀ f, Base S h d f → f S.u = f S.a
      · exact Or.inl ⟨ha,hc⟩
      push_neg at hc
      obtain ⟨f,hf,hn⟩ := hc
      refine Or.inr ⟨hb,fun g hg => ?_⟩
      by_contra ho
      let t := fun v => decide (f v = f S.u ∧ g v = g S.u)
      have ht : Base S h d t := by
        constructor
        · intro e he
          simp only [t,hf.1 e he,hg.1 e he]
        · intro j hj
          simp only [t,hf.2 j hj,hg.2 j hj]
      have ht' : t S.a = t S.b := by simp [t,Ne.symm hn,Ne.symm ho]
      have hc := gap_equal H hi ht ht' S.u S.a
      simp [t,Ne.symm hn] at hc
    · exact Or.inl ⟨ha,fun f hf => relate f hf.1 _ (fun _ => rfl) (fun h => (hb h).elim)⟩
  · by_cases hb : 0 < S.mass h S.b
    · exact Or.inr ⟨hb,fun f hf => relate f hf.1 _ (fun h => (ha h).elim) (fun _ => rfl)⟩
    have he := relate (fun _ => true) (fun _ _ => rfl) false
      (fun h => (ha h).elim) (fun h => (hb h).elim)
    contradiction

end
end RailFold

/-!
## Parity before and after the change

Each internal step has the parity of the new link.
Change this parity by the sum of two counts.
Count external contacts at the first tip and links to the last tip.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {h : E → ℕ} {d : Fin n → ℕ} {m : ℕ}

section
variable (H : Row S.front (pack h d (fun _ => m)))
include H

theorem front_even (f : V → ZMod 2) :
    (∑ e, (h e : ZMod 2) * (f (S.move e).1 + f (S.move e).2)) +
    ((∑ i, (d i : ZMod 2) * (f (S.step i).1 + f (S.step i).2)) +
    m * (f S.u + f S.a)) = 0 := by
  simpa [Site.front,pack,Fintype.sum_sum_type] using H.even f

theorem step_mod (i : Fin n) : (d i : ZMod 2) = m := by
  let f := S.paint i (1 : ZMod 2) 0 (fun _ => 0)
  have h1 : (∑ e, (h e : ZMod 2) * (f (S.move e).1 + f (S.move e).2)) = 0 := by
    apply sum_eq_zero
    intro e _
    dsimp only [Site.move,f]
    rw [S.paint_off _ _ _ _ (S.left e)]
    rcases S.end_cases e with ha | hb | ho
    · simp [ha,Site.paint_b]
    · simp [hb,Ne.symm S.ne,Site.paint_b]
    · rw [if_neg (show (S.g e).2 ≠ S.a from ho 0), S.paint_off _ _ _ _ ho]
      simp
  have h2 : (∑ j, (d j : ZMod 2) * (f (S.step j).1 + f (S.step j).2)) = d i := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [f,Site.step,Site.paint_path]
    · intro j _ hj
      dsimp only [f]
      rw [S.paint_step _ _ _ _ hj,zmod_two_double,mul_zero]
  have hh := front_even H f
  rw [h1,h2,zero_add] at hh
  simp only [f,S.paint_off _ _ _ _ S.off,S.paint_a,zero_add,mul_one] at hh
  exact add_right_cancel (hh.trans (zmod_two_double _).symm)

theorem mass_mod : ((S.mass h S.a : ℕ) : ZMod 2) + (S.mass h S.b : ℕ) = m := by
  let i : Fin n := ⟨0,S.pos⟩
  let f := S.paint i (1 : ZMod 2) 1 (fun _ => 0)
  have h1 : (∑ e, (h e : ZMod 2) * (f (S.move e).1 + f (S.move e).2)) =
      ((S.mass h S.a : ℕ) : ZMod 2) + (S.mass h S.b : ℕ) := by
    simp only [Site.mass,Nat.cast_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    dsimp only [Site.move,f]
    rw [S.paint_off _ _ _ _ (S.left e)]
    rcases S.end_cases e with ha | hb | ho
    · simp [ha,Site.paint_b,S.ne]
    · simp [hb,Ne.symm S.ne,Site.paint_b]
    · have ha : (S.g e).2 ≠ S.a := ho 0
      have hb : (S.g e).2 ≠ S.b := ho _
      simp only [if_neg ha,if_neg hb,S.paint_off _ _ _ _ ho]
      simp
  have h2 : (∑ j, (d j : ZMod 2) * (f (S.step j).1 + f (S.step j).2)) = 0 := by
    apply sum_eq_zero
    intro j _
    simp [f,Site.step,Site.paint_path,zmod_two_double]
  have hh := front_even H f
  rw [h1,h2,zero_add] at hh
  simp only [f,S.paint_off _ _ _ _ S.off,S.paint_a,zero_add,mul_one] at hh
  exact add_right_cancel (hh.trans (zmod_two_double _).symm)
end

omit [Fintype E] [DecidableEq V] in
private theorem step_sum (f : V → ZMod 2) (hd : ∀ i, (d i : ZMod 2) = m) :
    (∑ j, (d j : ZMod 2) * (f (S.step j).1 + f (S.step j).2)) = m * (f S.a + f S.b) := by
  have he := (Fin.sum_univ_castSucc (fun j => f (S.p j))).symm.trans
    (Fin.sum_univ_succ (fun j => f (S.p j)))
  simp only [hd,← mul_sum,Site.step,sum_add_distrib,Site.a,Site.b]
  congr 1
  apply add_right_cancel (b := f (S.p (Fin.last n)))
  calc
    _ = (∑ i : Fin n, f (S.p i.succ)) +
        ((∑ i : Fin n, f (S.p i.castSucc)) + f (S.p (Fin.last n))) := by ac_rfl
    _ = _ := by rw [he,add_left_comm,zmod_two_double,add_assoc,zmod_two_double]

theorem back_even (H : Row S.front (pack h d (fun _ => m)))
    {p q : ℕ} {d' : Fin n → ℕ} (hu : (p : ZMod 2) + q = m)
    (hp : ∀ i, (d' i : ZMod 2) = (S.mass h S.a : ℕ) + (p : ZMod 2))
    (f : V → ZMod 2) :
    let k := pack h d' (fun b : Bool => if b then p else q)
    ∑ e, (k e : ZMod 2) * (f (S.back e).1 + f (S.back e).2) = 0 := by
  have h1 : (∑ e, (h e : ZMod 2) * (f (S.move e).1 + f (S.move e).2)) =
      (∑ e, (h e : ZMod 2) * (f (S.g e).1 + f (S.g e).2)) +
      ((S.mass h S.a : ℕ) : ZMod 2) * (f S.a + f S.b) := by
    simp only [Site.mass,Nat.cast_sum,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases ha : (S.g e).2 = S.a
    · simp only [Site.move,ha,if_true,← mul_add,add_assoc,← add_assoc (f S.a),
        zmod_two_double,zero_add]
    · simp [Site.move,ha]
  have head := front_even H f
  rw [h1,step_sum f (step_mod H),← hu] at head
  have he : ∀ i, (d' i : ZMod 2) = ↑(S.mass h S.a + p : ℕ) := by
    intro i
    rw [Nat.cast_add,hp]
  simp only [Site.back,pack,Fintype.sum_sum_type,Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,
    if_true,Bool.false_eq_true,if_false]
  rw [step_sum f he,Nat.cast_add]
  refine Eq.trans ?_ head
  linear_combination - (q : ZMod 2) * (zmod_two_double (f S.a))

end
end RailFold

/-!
## Forced and free links

A forced copy of a link uses one exterior contact at the opposite tip.
Each tip can receive free copies. The path steps supply the required parity.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {h : E → ℕ} {d : Fin n → ℕ} {m : ℕ}

private theorem step_rem (H : Row S.front (pack h d (fun _ => m))) (i : Fin n) :
    d i % 2 = m % 2 := by
  simpa only [ZMod.val_natCast] using congrArg ZMod.val (step_mod H i)

private theorem contact_rem (H : Row S.front (pack h d (fun _ => m))) :
    (S.mass h S.a + S.mass h S.b) % 2 = m % 2 := by
  have hh := mass_mod H
  rw [← Nat.cast_add] at hh
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hh

private theorem stitch (H : Row S.front (pack h d (fun _ => m)))
    (p q : ℕ) (hu : (p + q) % 2 = m % 2)
    (hpar : ∀ i, 2 - (S.mass h S.a + p) % 2 ≤ d i ∨
      d i = 0 ∧ (S.mass h S.a + p) % 2 = 0)
    (hc : ∀ f, Base S h d f → (0 < p → f S.u = f S.a) → (0 < q → f S.u = f S.b) →
      ∀ v w, f v = f w) :
    ∃ d' : Fin n → ℕ, d' ≤ d ∧
      Row S.back (pack h d' (fun t : Bool => if t then p else q)) := by
  let d' := fun i => if d i = 0 then 0 else 2 - (S.mass h S.a + p) % 2
  refine ⟨d',fun i => ?_,back_even H ?_ ?_,?_⟩
  · have := hpar i
    dsimp only [d']
    split <;> omega
  · rw [← Nat.cast_add,ZMod.eq_iff_modEq_nat]
    exact hu
  · intro i
    rw [← Nat.cast_add,ZMod.eq_iff_modEq_nat]
    unfold Nat.ModEq
    have := hpar i
    dsimp only [d']
    split <;> omega
  · intro f hf
    refine hc f ⟨fun e => hf (.inl e), fun i hi => ?_⟩
      (hf (.inr (.inr true))) (hf (.inr (.inr false)))
    apply hf (.inr (.inl i))
    change 0 < d' i
    simp only [d',if_neg hi.ne']
    exact Nat.sub_pos_of_lt (Nat.mod_lt _ (by decide))

private theorem intact (H : Row S.front (pack h d (fun _ => m)))
    (hd : ∀ i, 0 < d i) (p q : ℕ) (hu : (p + q) % 2 = m % 2)
    (hlink : 0 < m → 0 < p+q) (hpar : m % 2 = 1 → (S.mass h S.a + p) % 2 = 1) :
    ∃ d' : Fin n → ℕ, d' ≤ d ∧
      Row S.back (pack h d' (fun t : Bool => if t then p else q)) := by
  refine stitch H p q hu (fun i => ?_) ?_
  · have := hd i
    have := step_rem H i
    left
    omega
  · intro f hf hp hq
    have hab := path_agrees (fun j => hf.2 j (hd j))
    refine back_conn H hf hab (fun hm => ?_)
    by_cases hpos : 0 < p
    · exact hp hpos
    · exact (hq (by have := hlink hm; omega)).trans hab.symm

/-- Use the two initial links. A free count of two permits all three splits. -/
theorem repair (H : Row S.front (pack h d (fun _ => m))) :
    ∃ s t f : ℕ, s ≤ S.mass h S.b ∧ t ≤ S.mass h S.a ∧ s+t+f ≤ m ∧
      ∀ p q : ℕ, p+q=f → ∃ d' : Fin n → ℕ, d' ≤ d ∧
      Row S.back (pack h d' (fun b : Bool => if b then s+p else t+q)) := by
  have he := contact_rem H
  by_cases hm : m % 2 = 1
  · refine ⟨S.mass h S.b % 2,S.mass h S.a % 2,0,by omega,by omega,by omega,?_⟩
    intro p q hp
    refine intact H (fun i => ?_) _ _ (by omega) (by omega) (by omega)
    have := step_rem H i
    omega
  by_cases hd : ∀ i, 0 < d i
  · refine ⟨0,0,if m = 0 then 0 else 2,Nat.zero_le _,Nat.zero_le _,?_,?_⟩
    · split <;> omega
    intro p q hp
    split at hp <;> exact intact H hd _ _ (by omega) (by omega) (by omega)
  push_neg at hd
  obtain ⟨i,hi⟩ := hd
  have hz := Nat.eq_zero_of_le_zero hi
  have hpos := gap_pos H hz
  by_cases ha : S.mass h S.a % 2 = 1
  · refine ⟨1,1,0,by omega,by omega,by omega,?_⟩
    intro p q hp
    refine stitch H _ _ (by omega) (fun j => ?_) (fun f hf h1 h2 => ?_)
    · have := step_rem H j
      omega
    exact gap_equal H hz hf ((h1 (by omega)).symm.trans (h2 (by omega)))
  rcases gap_anchor H hz with ⟨hh,hh'⟩|⟨hh,hh'⟩
  · refine ⟨0,2,0,by omega,by omega,by omega,?_⟩
    intro p q hp
    refine stitch H _ _ (by omega) (fun j => ?_) (fun f hf _ h2 => ?_)
    · have := step_rem H j
      omega
    exact gap_equal H hz hf ((hh' f hf).symm.trans (h2 (by omega)))
  · refine ⟨2,0,0,by omega,by omega,by omega,?_⟩
    intro p q hp
    refine stitch H _ _ (by omega) (fun j => ?_) (fun f hf h1 _ => ?_)
    · have := step_rem H j
      omega
    exact gap_equal H hz hf ((h1 (by omega)).symm.trans (hh' f hf))

#print axioms repair

end
end RailFold
