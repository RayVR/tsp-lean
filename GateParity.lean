import GateRing

/-!
# Two cases for gate parity

Each cut has an even number of red edges.
If a gate or arm pair has two colors, each cell has a path of seven single-color links.
With degree two, consecutive links have different colors.
-/

namespace GateRing
open Finset RailBridge

private theorem cut_mono {T : Finset E} (ht : EvenState edge T)
    (p : V → Bool) (a b : E × E)
    (hp : ∀ e : E, (p (edge e).1 != p (edge e).2) =
      ((((e == a.1) != (e == a.2)) != (e == b.1)) != (e == b.2))) :
    Mono T a ↔ Mono T b := by
  have hxor : ∀ x y : Bool,
      (if x then (1 : ZMod 2) else 0) + (if y then 1 else 0) =
      if (x != y) then 1 else 0 := by decide
  have h0 := ht (fun v => if p v then 1 else 0)
  have hf : ∀ e : E,
      (if p (edge e).1 then (1 : ZMod 2) else 0) +
      (if p (edge e).2 then 1 else 0) =
      (if e = a.1 then 1 else 0) + (if e = a.2 then 1 else 0) +
      (if e = b.1 then 1 else 0) + (if e = b.2 then 1 else 0) := by
    intro e
    rw [hxor, hp e, ← hxor, ← hxor, ← hxor]
    simp only [beq_iff_eq]
  simp_rw [hf, sum_add_distrib, sum_ite_eq'] at h0
  simp only [Mono]
  by_cases h1 : a.1 ∈ T <;> by_cases h2 : a.2 ∈ T <;>
    by_cases h3 : b.1 ∈ T <;> by_cases h4 : b.2 ∈ T <;>
    simp [h1, h2, h3, h4] at h0 ⊢ <;> revert h0 <;> decide

variable {T : Finset E}

private theorem same_gate (he : EvenState edge T) (i : I) :
    Mono T (gate i) ↔ Mono T (gate 0) := by
  have step (j : I) : Mono T (gate j) ↔ Mono T (gate (j + 1)) := by
    refine cut_mono he (fun v => v.1 == j + 1) _ _ ?_
    revert j
    decide +kernel
  fin_cases i
  · rfl
  · exact (step 0).symm
  · exact step 2

private theorem same_arms (he : EvenState edge T) (i : I) (t : Bool) :
    Mono T (arms i t) ↔ Mono T (gate 0) := by
  refine Iff.trans ?_ (same_gate he (if t then i else i-1))
  refine cut_mono he (fun v => (v.1 == i) &&
    (if t then (v.2 == 6 || v.2 == 7) else (v.2 == 2 || v.2 == 3))) _ _ ?_
  revert i t
  decide +kernel

private theorem along (he : EvenState edge T) (i : I) (s : Bool) (j : Fin 7) :
    Mono T (path i s j) ↔ Mono T (path i s 0) := by
  refine Fin.induction Iff.rfl (fun k ih => ?_) j
  refine Iff.trans ?_ ih
  refine cut_mono he (fun v => v == joint i s k) _ _ ?_
  clear ih
  revert i s k
  decide +kernel

theorem gate_cases (he : EvenState edge T) :
    ((∀ i, Mono T (gate i)) ∧ (∀ i t, Mono T (arms i t))) ∨
    (∀ i, ∃ s, ∀ j, Mono T (path i s j)) := by
  by_cases hg : Mono T (gate 0)
  · exact Or.inl ⟨fun i => (same_gate he i).mpr hg, fun i t => (same_arms he i t).mpr hg⟩
  right
  intro i
  have ha : ¬ Mono T (arms i false) := fun h => hg ((same_arms he i false).mp h)
  by_cases h0 : Mono T (path i false 0)
  · exact ⟨false, fun j => (along he i false j).mpr h0⟩
  refine ⟨true, fun j => (along he i true j).mpr ?_⟩
  simp only [Mono, arms, path, Matrix.cons_val_zero] at ha h0 ⊢
  tauto

private lemma joint_inc (i : I) (s : Bool) (k : Fin 6) (e : E) :
    (if (edge e).1 = joint i s k then 1 else 0) +
      (if (edge e).2 = joint i s k then 1 else 0) =
    (if e = (path i s k.castSucc).1 then 1 else 0) +
      (if e = (path i s k.castSucc).2 then 1 else 0) +
      (if e = (path i s k.succ).1 then 1 else 0) +
      (if e = (path i s k.succ).2 then 1 else 0) := by
  revert i s k e
  decide +kernel

private lemma step_flip (ht : Factor T) (i : I) (s : Bool) (k : Fin 6)
    (ha : Mono T (path i s k.castSucc)) (hb : Mono T (path i s k.succ)) :
    (path i s k.succ).1 ∈ T ↔ (path i s k.castSucc).1 ∉ T := by
  have h := ht (fun u => if u = joint i s k then 1 else 0)
  simp only [sum_ite_eq', mem_univ, if_true, mul_one] at h
  simp_rw [joint_inc, sum_add_distrib, sum_ite_eq'] at h
  unfold Mono at ha hb
  by_cases h1 : (path i s k.castSucc).1 ∈ T <;>
    by_cases h2 : (path i s k.succ).1 ∈ T <;>
    simp_all

theorem alternates (ht : Factor T) (i : I) (s : Bool) (hm : ∀ j, Mono T (path i s j)) :
    ∀ j : Fin 7, (path i s j).1 ∈ T ↔
      if j.val % 2 = 0 then (path i s 0).1 ∈ T else (path i s 0).1 ∉ T := by
  intro j
  refine Fin.induction ?_ ?_ j
  · simp
  · intro k ih
    rw [step_flip ht i s k (hm k.castSucc) (hm k.succ), ih]
    simp only [Fin.coe_castSucc, Fin.val_succ]
    by_cases hk : k.val % 2 = 0
    · have hk1 : (k.val + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]
    · have hk1 : (k.val + 1) % 2 = 0 := by omega
      simp [hk, hk1]

#print axioms gate_cases
#print axioms alternates

end GateRing
