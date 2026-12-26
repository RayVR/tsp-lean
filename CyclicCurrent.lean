import ParityCharacter
import Mathlib.Data.ZMod.Basic

/-!
# A cyclic edge variable with a prescribed boundary

An edge of odd value costs one copy. A nonzero even value costs two.
At each vertex the sum of outgoing values less the sum of incoming
values is two modulo twice the specified size.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

variable {V E R : Type} [Fintype E] [CommRing R] {g : E → V × V} {T : Finset E}

/-- A current with poles u and v inside the edge set T. -/
private def Sends (g : E → V × V) (T : Finset E) (R : Type) [CommRing R] (u v : V) : Prop :=
  ∃ y : E → R, (∀ e ∉ T, y e = 0) ∧
    ∀ f : V → R, (∑ e, y e * (f (g e).1 - f (g e).2)) = f u - f v

private theorem Sends.symm {u v : V} (h : Sends g T R u v) : Sends g T R v u := by
  obtain ⟨y,hy,he⟩ := h
  exact ⟨-y,fun e h => by simp [hy e h],fun f => by simp [neg_mul,he]⟩

private theorem Sends.trans {u v w : V} (h : Sends g T R u v) (k : Sends g T R v w) :
    Sends g T R u w := by
  obtain ⟨y,hy,he⟩ := h
  obtain ⟨z,hz,hf⟩ := k
  exact ⟨y+z,fun e h => by simp [hy e h,hz e h],fun f => by simp [add_mul,sum_add_distrib,he,hf]⟩

private theorem sends_of_connected (R : Type) [CommRing R] (hc : Connected g T) (u v : V) :
    Sends g T R u v := by
  classical
  let q (x : V) := decide (Sends g T R x v)
  have h (e : E) (he : e ∈ T) : q (g e).1 = q (g e).2 := by
    have ha : Sends g T R (g e).1 (g e).2 := by
      refine ⟨fun a => if a = e then 1 else 0,?_,fun f => by simp [ite_mul]⟩
      exact fun a ha => if_neg (show a ≠ e from fun h => ha (h.symm ▸ he))
    have hb : Sends g T R (g e).1 v ↔ Sends g T R (g e).2 v :=
      ⟨fun k => ha.symm.trans k,fun k => ha.trans k⟩
    simp only [q,decide_eq_decide,hb]
  have hv : Sends g T R v v := ⟨0,by simp,by simp⟩
  exact of_decide_eq_true ((hc q h u v).trans (decide_eq_true hv))

variable [Fintype V] [DecidableEq V]

def current (g : E → V × V) (z : E → R) (v : V) : R :=
  ∑ e, ((if (g e).1 = v then z e else 0) - (if (g e).2 = v then z e else 0))

theorem current_sum (g : E → V × V) (z : E → R) (f : V → R) :
    (∑ v, current g z v * f v) = ∑ e, z e * (f (g e).1 - f (g e).2) := by
  simp only [current,sum_mul]
  rw [sum_comm]
  simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]

theorem current_zero (g : E → V × V) (z : E → R) : ∑ v, current g z v = 0 := by
  simpa using current_sum g z (fun _ => 1)

omit [DecidableEq V] in
private theorem send_all [Nonempty V] (hc : Connected g T)
    {b : V → R} (hz : ∑ v, b v = 0) (hd : ∀ v, ∃ a, 2 * a = b v) :
    ∃ y : E → R, (∀ e ∉ T, y e = 0) ∧ ∀ f : V → R,
      (∑ e, 2 * y e * (f (g e).1 - f (g e).2)) = ∑ v, b v * f v := by
  classical
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  choose z ht he using fun v => sends_of_connected R hc v r
  choose a ha using hd
  refine ⟨fun e => ∑ v, a v * z v e,fun e h => by simp [fun v => ht v e h],fun f => ?_⟩
  simp_rw [mul_sum,sum_mul,← mul_assoc,ha]
  rw [sum_comm]
  simp_rw [mul_assoc,← mul_sum,he,mul_sub]
  rw [sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]

variable {s : ℕ}
local notation "R₂" => ZMod 2
local notation "C" => ZMod (2*s)

def parity (s : ℕ) := ZMod.castHom (dvd_mul_right 2 s) (ZMod 2)

def copies (x : C) : ℕ := if x = 0 then 0 else if parity s x = 0 then 2 else 1

theorem current_pairing {z : E → C} (f : V → C)
    (hz : ∀ v, f v ≠ 0 → current g z v = 2) :
    (∑ e, z e * (f (g e).1 - f (g e).2)) = 2 * ∑ v, f v := by
  rw [← current_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = 0
  · rw [h,mul_zero,mul_zero]
  rw [hz i h]

private theorem doubled [NeZero (2*s)] {x : C} (hx : parity s x = 0) :
    ∃ a : C, 2*a = x := by
  have hp : (x.val : R₂) = 0 := by
    rw [← map_natCast (parity s),ZMod.natCast_zmod_val,hx]
  obtain ⟨k,hk⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hp
  refine ⟨k,?_⟩
  have he := ZMod.natCast_zmod_val x
  rw [hk,Nat.cast_mul,Nat.cast_ofNat] at he
  exact he

omit [Fintype V] in
theorem parity_current (z : E → C) (v : V) :
    parity s (current g z v) = current g (fun e => parity s (z e)) v := by
  simp [current,map_sum,apply_ite (parity s)]

omit [Fintype V] in
private theorem even_current [DecidableEq E] {S : Finset E} (he : EvenState g S) (v : V) :
    current g (fun e => if e ∈ S then (1 : R₂) else 0) v = 0 := by
  have hp := he (fun i => if i = v then 1 else 0)
  refine Eq.trans ?_ hp
  rw [current]
  conv_rhs => rw [← univ_inter S,← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e ∈ S <;> simp [h,CharTwo.sub_eq_add]

omit [Fintype V] in
theorem current_add (x y : E → R) (v : V) :
    current g (fun e => x e + y e) v = current g x v + current g y v := by
  rw [current,current,current,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

theorem two_of_edges [NeZero (2*s)] [DecidableEq E]
    (r : V) {S F : Finset E} (he : EvenState g S)
    (hc : Connected g (S ∪ F)) :
    ∃ z : E → C, (∀ v, v ≠ r → current g z v = 2) ∧
      ∀ e, copies (z e) ≤ (if e ∈ S then 1 else 0) + 2 * (if e ∈ F then 1 else 0) := by
  let w (e : E) : C := if e ∈ S then 1 else 0
  haveI : Nonempty V := ⟨r⟩
  let b (v : V) := 2 - (if v = r then (Fintype.card V : C) * 2 else 0) - current g w v
  have hz : ∑ v, b v = 0 := by
    simp [b,sum_sub_distrib,current_zero,nsmul_eq_mul]
  have hd (v) : ∃ a : C, 2*a = b v := by
    apply doubled
    simp [b,w,map_ofNat,apply_ite (parity s),parity_current,even_current he,
      show (2 : R₂) = 0 by decide]
  obtain ⟨y,hy,ht⟩ := send_all hc hz hd
  refine ⟨fun e => w e + 2 * y e,fun v hvr => ?_,fun e => ?_⟩
  · have hv := ht (fun i => if i = v then 1 else 0)
    rw [← current_sum g (fun e => 2 * y e) (fun i => if i = v then 1 else 0)] at hv
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at hv
    rw [current_add w (fun e => 2 * y e),hv]
    simp [b,hvr]
  by_cases h : e ∈ S
  · have hp : parity s (w e + 2 * y e) = 1 := by
      simp [w,h,map_ofNat,show (2 : R₂) = 0 by decide]
    simp only [copies,if_pos h,hp,one_ne_zero,if_false]
    split <;> omega
  by_cases hf : e ∈ F
  · simp only [copies,if_pos hf,if_neg h,zero_add,mul_one]
    split_ifs <;> decide
  simp [copies,w,h,hf,hy e (by simp [h,hf])]

#print axioms current_pairing
#print axioms two_of_edges

theorem copies_parity (a : C) : (copies a : R₂) = parity s a := by
  by_cases h : a = 0
  · simp [h,copies]
  by_cases k : parity s a = 0
  · simp [copies,h,k,show (2 : R₂) = 0 by decide]
  have he : parity s a = 1 := by
    generalize parity s a = u at k ⊢
    fin_cases u <;> simp_all
  simp [copies,h,he]

theorem copies_pos {a : C} (h : a ≠ 0) : 0 < copies a := by
  rw [copies,if_neg h]
  split <;> decide

/-- The odd edges give even degree at all sites with the prescribed boundary. -/
theorem even_on {z : E → C} (f : V → R₂)
    (hz : ∀ v, f v ≠ 0 → current g z v = 2) :
    (∑ e, (copies (z e) : R₂) * (f (g e).1 + f (g e).2)) = 0 := by
  simp_rw [copies_parity,← CharTwo.sub_eq_add]
  rw [← current_sum g (fun e => parity s (z e)) f]
  refine sum_eq_zero fun i _ => ?_
  by_cases h : f i = 0
  · rw [h,mul_zero]
  rw [← parity_current,hz i h,map_ofNat,show (2 : R₂) = 0 by decide,zero_mul]

/-- A closed set with the prescribed boundary has order divisible by s. -/
theorem multiple_on {z : E → C} {U : Finset V} (hz : ∀ v ∈ U, current g z v = 2)
    (hU : ∀ e, z e ≠ 0 → ((g e).1 ∈ U ↔ (g e).2 ∈ U)) : s ∣ #U := by
  let f (i : V) : C := if i ∈ U then 1 else 0
  have he : 2 * ∑ v, f v = 0 := by
    have hv (v) (h : f v ≠ 0) : current g z v = 2 :=
      hz v (by by_contra h'; simp [f,h'] at h)
    rw [← current_pairing f hv]
    refine sum_eq_zero fun e _ => ?_
    by_cases h : z e = 0
    · rw [h,zero_mul]
    simp only [f,hU e h,sub_self,mul_zero]
  simp only [f,sum_boole,filter_mem_eq_inter,univ_inter] at he
  have h : ((↑(2 * #U) : C)) = 0 := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using he
  exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h))

#print axioms even_on
#print axioms multiple_on

/-- The current condition may fail at one specified root. -/
theorem current_of_tours [NeZero (2*s)] (r : V) (hc : Connected g univ)
    {b : E → ℝ} (hb : ∀ e, 0 ≤ b e) (ht : TourBudget g r b)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ z : E → C, (∀ v, v ≠ r → current g z v = 2) ∧ (∑ e, (copies (z e) : ℝ) * w e) ≤ ∑ e, b e * w e := by
  classical
  obtain ⟨S,F,he,hF,hc⟩ := priced_parity r hc hb ht w hw
  obtain ⟨z,hz,hl⟩ := two_of_edges (s := s) r he hF
  refine ⟨z,hz,le_trans ?_ hc⟩
  calc
    _ ≤ ∑ e, (↑((if e ∈ S then 1 else 0) + 2 * (if e ∈ F then 1 else 0) : ℕ) : ℝ) * w e :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hl e) (hw e)
    _ = _ := by
      simp [add_mul,mul_assoc,ite_mul,sum_add_distrib,← sum_filter,← mul_sum]

#print axioms current_of_tours

end
end RailBridge.Residues
