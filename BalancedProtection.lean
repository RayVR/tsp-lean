import FractionalCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
Sparse balanced data gives a one-round protection matrix on the complete directed graph.
-/

namespace DirectedGap

open Finset

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- A scaled point in the balanced asymmetric tour cone. -/
structure ATbal (q : ℝ) (x : V → V → ℝ) : Prop where
  nonneg_q : 0 ≤ q
  box : ∀ u v, 0 ≤ x u v ∧ x u v ≤ q
  loop : ∀ u, x u u = 0
  balance : ∀ u, (∑ v, x u v) = ∑ v, x v u
  outCut : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
    q ≤ ∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0
  inCut : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
    q ≤ ∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0

/-- A one-round Lovász–Schrijver protection matrix. -/
def Protected (x : V → V → ℝ) : Prop :=
  ∃ matrix : Option (V × V) → Option (V × V) → ℝ,
    (∀ i j, matrix i j = matrix j i) ∧ matrix none none = 1 ∧
    (∀ u v, matrix none (some (u,v)) = x u v) ∧
    (∀ u v, matrix (some (u,v)) (some (u,v)) = x u v) ∧
    (∀ u v, ATbal (x u v) (fun a b => matrix (some (u,v)) (some (a,b)))) ∧
    ∀ u v, ATbal (1-x u v)
      (fun a b => matrix none (some (a,b)) - matrix (some (u,v)) (some (a,b)))

private def sparse (src dst : E → V) (a : E → ℝ) (u v : V) : ℝ :=
  ∑ e, if src e = u ∧ dst e = v then a e else 0

omit [Fintype V] in
private theorem sparse_apply (src dst : E → V)
    (hinj : Function.Injective (fun e => (src e,dst e))) (a : E → ℝ) (e : E) :
    sparse src dst a (src e) (dst e) = a e := by
  unfold sparse
  rw [sum_eq_single e]
  · simp
  · intro f _ hfe
    by_cases h : src f = src e ∧ dst f = dst e
    · exact False.elim (hfe (hinj (Prod.ext h.1 h.2)))
    · simp [h]
  · simp

omit [Fintype V] in
private theorem sparse_eq_zero (src dst : E → V) (a : E → ℝ) {u v : V}
    (h : ¬∃ e, src e = u ∧ dst e = v) : sparse src dst a u v = 0 := by
  unfold sparse
  apply sum_eq_zero
  intro e _
  split
  · next he => exact False.elim (h ⟨e,he⟩)
  · rfl

private theorem sparse_sum (src dst : E → V) (a : E → ℝ) (F : V → V → ℝ) :
    (∑ u, ∑ v, F u v * sparse src dst a u v) =
      ∑ e, F (src e) (dst e) * a e := by
  unfold sparse
  simp_rw [mul_sum]
  calc
    _ = ∑ u, ∑ e, ∑ v, F u v * (if src e = u ∧ dst e = v then a e else 0) := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
    _ = ∑ e, ∑ u, ∑ v, F u v * (if src e = u ∧ dst e = v then a e else 0) := by
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro e _
      rw [sum_eq_single (src e)]
      · rw [sum_eq_single (dst e)]
        · simp
        · intro v _ hv
          simp [Ne.symm hv]
        · simp
      · intro u _ hu
        simp [Ne.symm hu]
      · simp

private theorem sparse_row (src dst : E → V) (a : E → ℝ) (u : V) :
    (∑ v, sparse src dst a u v) = ∑ e, if src e = u then a e else 0 := by
  unfold sparse
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : src e = u <;> simp [h]

private theorem sparse_col (src dst : E → V) (a : E → ℝ) (u : V) :
    (∑ v, sparse src dst a v u) = ∑ e, if dst e = u then a e else 0 := by
  unfold sparse
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : dst e = u <;> simp [h]

private theorem sparse_cut (src dst : E → V) (a : E → ℝ) (f : V → Bool)
    (b : Bool) :
    (∑ u, ∑ v, if f u = b ∧ f v = !b then sparse src dst a u v else 0) =
      ∑ e, if f (src e) = b ∧ f (dst e) = !b then a e else 0 := by
  calc
    _ = ∑ u, ∑ v, (if f u = b ∧ f v = !b then 1 else 0) *
        sparse src dst a u v := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      split <;> simp_all
    _ = ∑ e, (if f (src e) = b ∧ f (dst e) = !b then 1 else 0) * a e :=
      sparse_sum src dst a _
    _ = _ := by
      apply sum_congr rfl
      intro e _
      split <;> simp_all

private theorem sparse_scaled (src dst : E → V)
    (hinj : Function.Injective (fun e => (src e,dst e))) (hloop : ∀ e, src e ≠ dst e)
    (A : E → ℕ) (q : ℕ)
    (hbox : ∀ e, A e ≤ q)
    (hflow : ∀ f : V → Bool,
      ∑ e, (A e : ℤ) * ((if f (src e) then 1 else 0) - (if f (dst e) then 1 else 0)) = 0)
    (hcut : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      2*q ≤ ∑ e, if f (src e) ≠ f (dst e) then A e else 0) :
    ATbal (q/10 : ℝ) (sparse src dst (fun e => (A e : ℝ)/10)) := by
  have hdir (f : V → Bool) :
      (∑ e, if f (src e) = true ∧ f (dst e) = false then A e else 0) =
        ∑ e, if f (src e) = false ∧ f (dst e) = true then A e else 0 := by
    have hf := hflow f
    have heq :
        (∑ e, (A e : ℤ) *
          ((if f (src e) then 1 else 0) - (if f (dst e) then 1 else 0))) =
          ((∑ e, if f (src e) = true ∧ f (dst e) = false then A e else 0 : ℕ) : ℤ) -
          ((∑ e, if f (src e) = false ∧ f (dst e) = true then A e else 0 : ℕ) : ℤ) := by
      push_cast
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro e _
      cases hs : f (src e) <;> cases ht : f (dst e) <;> simp [hs,ht]
    rw [heq] at hf
    omega
  have hcross (f : V → Bool) :
      (∑ e, if f (src e) ≠ f (dst e) then A e else 0) =
        (∑ e, if f (src e) = true ∧ f (dst e) = false then A e else 0) +
        ∑ e, if f (src e) = false ∧ f (dst e) = true then A e else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases hs : f (src e) <;> cases ht : f (dst e) <;> simp [hs,ht]
  have hscale (f : V → Bool) (b : Bool) :
      (∑ e, if f (src e) = b ∧ f (dst e) = !b then (A e : ℝ)/10 else 0) =
        ((∑ e, if f (src e) = b ∧ f (dst e) = !b then A e else 0 : ℕ) : ℝ)/10 := by
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro e _
    split <;> simp_all
  constructor
  · positivity
  · intro u v
    by_cases hex : ∃ e, src e = u ∧ dst e = v
    · obtain ⟨e,rfl,rfl⟩ := hex
      rw [sparse_apply src dst hinj]
      constructor
      · positivity
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hbox e) (by norm_num)
    · have hz : sparse src dst (fun e => (A e : ℝ)/10) u v = 0 := by
        unfold sparse
        apply sum_eq_zero
        intro e _
        simp only [ite_eq_right_iff]
        exact fun h => False.elim (hex ⟨e,h⟩)
      rw [hz]
      exact ⟨le_rfl,by positivity⟩
  · intro u
    unfold sparse
    apply sum_eq_zero
    intro e _
    simp only [ite_eq_right_iff]
    exact fun h => False.elim (hloop e (h.1.trans h.2.symm))
  · intro u
    rw [sparse_row,sparse_col]
    have hb := hdir (fun v => decide (v = u))
    have hb' : (∑ e, if src e = u then A e else 0) =
        ∑ e, if dst e = u then A e else 0 := by
      calc
        _ = ∑ e, if src e = u ∧ dst e ≠ u then A e else 0 := by
          apply sum_congr rfl
          intro e _
          by_cases hs : src e = u
          · by_cases hd : dst e = u
            · exact False.elim (hloop e (hs.trans hd.symm))
            · simp [hs,hd]
          · simp [hs]
        _ = ∑ e, if src e ≠ u ∧ dst e = u then A e else 0 := by
          simpa [eq_comm] using hb.symm
        _ = _ := by
          apply sum_congr rfl
          intro e _
          by_cases hs : src e = u
          · by_cases hd : dst e = u
            · exact False.elim (hloop e (hs.trans hd.symm))
            · simp [hs,hd]
          · simp [hs]
    have hsout : (∑ e, if src e = u then (A e : ℝ)/10 else 0) =
        ((∑ e, if src e = u then A e else 0 : ℕ) : ℝ)/10 := by
      push_cast
      rw [sum_div]
      apply sum_congr rfl
      intro e _
      split <;> simp_all
    have hsin : (∑ e, if dst e = u then (A e : ℝ)/10 else 0) =
        ((∑ e, if dst e = u then A e else 0 : ℕ) : ℝ)/10 := by
      push_cast
      rw [sum_div]
      apply sum_congr rfl
      intro e _
      split <;> simp_all
    rw [hsout,hsin,hb']
  · intro f hf
    change (q:ℝ)/10 ≤ ∑ u, ∑ v,
      if f u = true ∧ f v = !true then sparse src dst (fun e => (A e:ℝ)/10) u v else 0
    rw [sparse_cut src dst _ f true,hscale]
    have hc := hcut f hf
    have hx := hcross f
    have hd := hdir f
    have : q ≤ ∑ e, if f (src e) = true ∧ f (dst e) = false then A e else 0 := by omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)
  · intro f hf
    change (q:ℝ)/10 ≤ ∑ u, ∑ v,
      if f u = false ∧ f v = !false then sparse src dst (fun e => (A e:ℝ)/10) u v else 0
    rw [sparse_cut src dst _ f false,hscale]
    have hc := hcut f hf
    have hx := hcross f
    have hd := hdir f
    have : q ≤ ∑ e, if f (src e) = false ∧ f (dst e) = true then A e else 0 := by omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)

omit [DecidableEq V] in
private theorem ATbal.zero : ATbal (V := V) 0 (fun _ _ => 0) where
  nonneg_q := le_rfl
  box := by simp
  loop := by simp
  balance := by simp
  outCut := by simp
  inCut := by simp

omit [DecidableEq V] in
private theorem ATbal.add {q r : ℝ} {x y : V → V → ℝ}
    (hx : ATbal q x) (hy : ATbal r y) : ATbal (q+r) (fun u v => x u v+y u v) where
  nonneg_q := add_nonneg hx.nonneg_q hy.nonneg_q
  box := fun u v => ⟨add_nonneg (hx.box u v).1 (hy.box u v).1,
    add_le_add (hx.box u v).2 (hy.box u v).2⟩
  loop := by intro u; rw [hx.loop,hy.loop,add_zero]
  balance := by intro u; simp_rw [sum_add_distrib,hx.balance u,hy.balance u]
  outCut := by
    intro f hf
    have h₁ := hx.outCut f hf
    have h₂ := hy.outCut f hf
    calc
      q+r ≤ (∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0) +
          ∑ u, ∑ v, if f u = true ∧ f v = false then y u v else 0 := add_le_add h₁ h₂
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro u _
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        split <;> simp_all
  inCut := by
    intro f hf
    have h₁ := hx.inCut f hf
    have h₂ := hy.inCut f hf
    calc
      q+r ≤ (∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0) +
          ∑ u, ∑ v, if f u = false ∧ f v = true then y u v else 0 := add_le_add h₁ h₂
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro u _
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        split <;> simp_all

private def sparseMatrix (src dst : E → V) (M : E → E → ℕ)
    (u v a b : V) : ℝ :=
  sparse src dst (fun e => sparse src dst (fun f => (M e f : ℝ)/10) a b) u v

omit [Fintype V] in
private theorem sparseMatrix_symm (src dst : E → V)
    (hinj : Function.Injective (fun e => (src e,dst e))) (M : E → E → ℕ)
    (hM : ∀ e f, M e f = M f e) (u v a b : V) :
    sparseMatrix src dst M u v a b = sparseMatrix src dst M a b u v := by
  by_cases he : ∃ e, src e = u ∧ dst e = v
  · obtain ⟨e,rfl,rfl⟩ := he
    by_cases hf : ∃ f, src f = a ∧ dst f = b
    · obtain ⟨f,rfl,rfl⟩ := hf
      unfold sparseMatrix
      rw [sparse_apply src dst hinj,sparse_apply src dst hinj,
        sparse_apply src dst hinj,sparse_apply src dst hinj,hM]
    · unfold sparseMatrix
      rw [sparse_apply src dst hinj,sparse_eq_zero src dst _ hf,
        sparse_eq_zero src dst _ hf]
  · unfold sparseMatrix
    rw [sparse_eq_zero src dst _ he]
    unfold sparse
    apply Eq.symm
    apply sum_eq_zero
    intro e _
    split
    · exact sparse_eq_zero src dst _ he
    · rfl

/-- Sparse balanced data gives a protected point with value three fifths. -/
theorem exists_protected [Nonempty E]
    (src dst : E → V) (hinj : Function.Injective (fun e => (src e,dst e)))
    (hloop : ∀ e, src e ≠ dst e) (M : E → E → ℕ)
    (hMsymm : ∀ e f, M e f = M f e) (hMdiag : ∀ e, M e e = 6)
    (hMlo : ∀ e f, 2 ≤ M e f) (hMhi : ∀ e f, M e f ≤ 6)
    (hflow : ∀ e (minus : Bool) (f : V → Bool),
      let A := if minus then fun g => 6-M e g else M e
      ∑ g, (A g : ℤ) *
        ((if f (src g) then 1 else 0) - (if f (dst g) then 1 else 0)) = 0)
    (hcut : ∀ e (minus : Bool) (f : V → Bool),
      let A := if minus then fun g => 6-M e g else M e
      let q := if minus then 4 else 6
      (∃ u v, f u ≠ f v) →
        2*q ≤ ∑ g, if f (src g) ≠ f (dst g) then A g else 0)
    (c : V → V → ℝ) :
    ∃ x : V → V → ℝ, Protected x ∧
      (∀ e, x (src e) (dst e) = 3/5) ∧
      (∀ u v, (¬∃ e, src e = u ∧ dst e = v) → x u v = 0) ∧
      (∑ u, ∑ v, c u v * x u v) = (3/5 : ℝ) * ∑ e, c (src e) (dst e) := by
  let x := sparse src dst (fun _ => (3/5 : ℝ))
  let X : Option (V × V) → Option (V × V) → ℝ
    | none, none => 1
    | none, some (u,v) => x u v
    | some (u,v), none => x u v
    | some (u,v), some (a,b) => sparseMatrix src dst M u v a b
  have hplus (e : E) :
      ATbal (V := V) (6/10 : ℝ) (sparse src dst (fun f => (M e f : ℝ)/10)) := by
    apply sparse_scaled src dst hinj hloop (M e) 6 (hMhi e)
    · simpa using hflow e false
    · simpa using hcut e false
  have hminus (e : E) : ATbal (V := V) (4/10 : ℝ)
      (sparse src dst (fun f => ((6-M e f : ℕ) : ℝ)/10)) := by
    apply sparse_scaled src dst hinj hloop (fun f => 6-M e f) 4
    · intro f
      have := hMlo e f
      omega
    · simpa using hflow e true
    · simpa using hcut e true
  have hbase : ATbal (V := V) 1 x := by
    let e : E := Classical.choice inferInstance
    have h := (hplus e).add (hminus e)
    convert h using 1
    · norm_num
    · funext u v
      unfold x sparse
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro f _
      by_cases hf : src f = u ∧ dst f = v
      · simp [hf,Nat.cast_sub (hMhi e f)]
        ring
      · simp [hf]
  refine ⟨x,?_,?_,?_,?_⟩
  · refine ⟨X,?_,rfl,?_,?_,?_,?_⟩
    · intro i j
      rcases i with _ | ⟨u,v⟩ <;> rcases j with _ | ⟨a,b⟩
      · rfl
      · rfl
      · rfl
      · exact sparseMatrix_symm src dst hinj M hMsymm u v a b
    · intro u v
      rfl
    · intro u v
      by_cases hex : ∃ e, src e = u ∧ dst e = v
      · obtain ⟨e,hu,hv⟩ := hex
        subst u
        subst v
        change sparseMatrix src dst M (src e) (dst e) (src e) (dst e) =
          sparse src dst (fun _ => (3/5 : ℝ)) (src e) (dst e)
        rw [sparseMatrix,sparse_apply src dst hinj,sparse_apply src dst hinj,
          sparse_apply src dst hinj,hMdiag]
        norm_num
      · change sparseMatrix src dst M u v u v = x u v
        rw [show x u v = 0 from sparse_eq_zero src dst _ hex]
        exact sparse_eq_zero src dst _ hex
    · intro u v
      by_cases hex : ∃ e, src e = u ∧ dst e = v
      · obtain ⟨e,hu,hv⟩ := hex
        subst u
        subst v
        change ATbal (x (src e) (dst e))
          (fun a b => sparseMatrix src dst M (src e) (dst e) a b)
        convert hplus e using 1
        · change sparse src dst (fun _ => (3/5 : ℝ)) (src e) (dst e) = 6/10
          rw [sparse_apply src dst hinj]
          norm_num
        · funext a b
          exact sparse_apply src dst hinj _ e
      · change ATbal (x u v) (fun a b => sparseMatrix src dst M u v a b)
        rw [show x u v = 0 from sparse_eq_zero src dst _ hex]
        convert (ATbal.zero (V := V)) using 1
        funext a b
        exact sparse_eq_zero src dst _ hex
    · intro u v
      by_cases hex : ∃ e, src e = u ∧ dst e = v
      · obtain ⟨e,hu,hv⟩ := hex
        subst u
        subst v
        change ATbal (1-x (src e) (dst e))
          (fun a b => x a b-sparseMatrix src dst M (src e) (dst e) a b)
        convert hminus e using 1
        · change 1-sparse src dst (fun _ => (3/5 : ℝ)) (src e) (dst e) = 4/10
          rw [sparse_apply src dst hinj]
          norm_num
        · funext a b
          rw [sparseMatrix,sparse_apply src dst hinj]
          unfold x sparse
          rw [← sum_sub_distrib]
          apply sum_congr rfl
          intro f _
          by_cases hf : src f = a ∧ dst f = b
          · simp [hf,Nat.cast_sub (hMhi e f)]
            ring
          · simp [hf]
      · change ATbal (1-x u v)
          (fun a b => x a b-sparseMatrix src dst M u v a b)
        rw [show x u v = 0 from sparse_eq_zero src dst _ hex]
        convert hbase using 1
        · ring
        · funext a b
          rw [show sparseMatrix src dst M u v a b = 0 from sparse_eq_zero src dst _ hex]
          ring
  · intro e
    change sparse src dst (fun _ => (3/5 : ℝ)) (src e) (dst e) = 3/5
    exact sparse_apply src dst hinj _ e
  · intro u v h
    exact sparse_eq_zero src dst _ h
  · change (∑ u, ∑ v, c u v * sparse src dst (fun _ => (3/5 : ℝ)) u v) = _
    rw [sparse_sum]
    calc
      _ = ∑ e, (3/5 : ℝ) * c (src e) (dst e) := by
        apply sum_congr rfl
        intro e _
        ring
      _ = _ := by rw [mul_sum]

#print axioms exists_protected

end

end DirectedGap
