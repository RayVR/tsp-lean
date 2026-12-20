import CircuitOffsets

/-!
# Linear forms for circuit offsets

The first label at a vertex is `f`. The second label is a value at each visit.
Its change at each visit to `v` is `s v * f v`.
-/

namespace RailBridge.Chords
open Finset Module
variable {V I K : Type} [Fintype V] [Field K] [CharP K 2]
    {R : Equiv.Perm (V × Bool)} {tag : V × Bool → I}
    {p : V × Bool → K} {s : V → K} {a : I → K}

abbrev VisitPair (V K : Type) := (V → K) × (V × Bool → K)

def primitives (R : Equiv.Perm (V × Bool)) (s : V → K) : Submodule K (VisitPair V K) where
  carrier := {x | ∀ e, x.2 (R e) - x.2 e = s e.1 * x.1 e.1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy e
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add]
    linear_combination hx e + hy e
  smul_mem' := by
    intro b x hx e
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    linear_combination b * hx e

def markConst (s f : V → K) : Prop :=
  ∀ v, s v ≠ 0 → ∀ u, s u ≠ 0 → f v = f u

noncomputable def portForm (tag : V × Bool → I) (s : V → K) (z : I → K) :
    VisitPair V K →ₗ[K] (VisitPair V K → K) where
  toFun x y := ∑ e : V × Bool, z (tag e) * s e.1 * x.1 e.1 * y.1 e.1
  map_add' x y := by
    ext w
    simp [mul_add, add_mul, sum_add_distrib]
  map_smul' b x := by
    ext w
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun e _ => by ring

noncomputable def testForm (tag : V × Bool → I) (p : V × Bool → K) (s : V → K) (a : I → K) :
    VisitPair V K →ₗ[K] (VisitPair V K → K) where
  toFun x y := ∑ e : V × Bool, (Label tag p a e * x.1 e.1 - x.2 e) * (s e.1 * y.1 e.1)
  map_add' x y := by
    ext w
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  map_smul' b x := by
    ext w
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun e _ => by ring

omit [CharP K 2] in
theorem testForm_change (z : I → K) (t : K) (x y : VisitPair V K) :
    testForm tag p s (a + t • z) x y =
      testForm tag p s a x y + t * portForm tag s z x y := by
  simp only [testForm, portForm, Label, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

omit [CharP K 2] in
theorem portForm_symm (z : I → K) (x y : VisitPair V K) :
    portForm tag s z x y = portForm tag s z y x :=
  sum_congr rfl fun e _ => by ring


omit [CharP K 2] in
theorem port_sum_change {y : VisitPair V K} (hy : y ∈ primitives R s)
    {d : V × Bool → K} (hd : ∀ e, d (R e) = d e) :
    (∑ e : V × Bool, d e * (s e.1 * y.1 e.1)) = 0 := by
  simp_rw [← show ∀ e, y.2 (R e) - y.2 e = s e.1 * y.1 e.1 from hy, mul_sub]
  rw [sum_sub_distrib, sub_eq_zero, ← Equiv.sum_comp R (fun e => d e * y.2 e)]
  exact sum_congr rfl fun e _ => by rw [hd]

omit [CharP K 2] in
theorem testForm_const (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    {x y : VisitPair V K} (hx : x ∈ primitives R s) (hy : y ∈ primitives R s)
    (hc : markConst s x.1) : testForm tag p s a x y = 0 := by
  have hr : ∃ r, ∀ v, s v ≠ 0 → x.1 v = r := by
    by_cases hn : ∃ v, s v ≠ 0
    · obtain ⟨v, hv⟩ := hn
      exact ⟨x.1 v, fun u hu => hc u hu v hv⟩
    exact ⟨0, fun v hv => (hn ⟨v, hv⟩).elim⟩
  obtain ⟨r, hr⟩ := hr
  let d := fun e => Label tag p a e * r - x.2 e
  have hd : ∀ e, d (R e) = d e := by
    intro e
    have hc' : s e.1 * (r - x.1 e.1) = 0 := by
      by_cases h : s e.1 = 0
      · rw [h, zero_mul]
      rw [hr e.1 h, sub_self, mul_zero]
    dsimp [d]
    linear_combination r * label_step ht hp a e - hx e + hc'
  rw [← port_sum_change hy hd]
  apply sum_congr rfl
  intro e _
  by_cases h : s e.1 = 0
  · simp [h]
  rw [hr e.1 h]

theorem Fits.test_zero (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    {f h : V → K} (hf : Fits R tag p a f h) :
    ∃ x ∈ primitives R s, x.1 = f ∧ ∀ y, testForm tag p s a x y = 0 := by
  let x : VisitPair V K := (f, fun e => Label tag p a e * f e.1 - h e.1)
  refine ⟨x, ?_, rfl, ?_⟩
  · intro e
    dsimp [x]
    linear_combination f e.1 * label_step ht hp a e - hf e
  intro y
  change (∑ e : V × Bool, (Label tag p a e * x.1 e.1 - x.2 e) * (s e.1 * y.1 e.1)) = 0
  simp only [x, sub_sub_cancel, Fintype.sum_prod_type, Fintype.sum_bool, CharTwo.add_self_eq_zero, sum_const_zero]

#print axioms testForm_const
#print axioms Fits.test_zero


theorem testForm_symm {x y : VisitPair V K}
    (hx : x ∈ primitives R s) (hy : y ∈ primitives R s) :
    testForm tag p s a x y = testForm tag p s a y x := by
  have hc (t : K) : 2 * t = 0 := by rw [two_mul, CharTwo.add_self_eq_zero]
  have step (e : V × Bool) :
      (Label tag p a e * x.1 e.1 - x.2 e) * (s e.1 * y.1 e.1) -
      (Label tag p a e * y.1 e.1 - y.2 e) * (s e.1 * x.1 e.1) =
      -(x.2 (R e) * y.2 (R e) - x.2 e * y.2 e) +
        (s e.1 * x.1 e.1) * (s e.1 * y.1 e.1) := by
    rw [show x.2 (R e) = _ from sub_eq_iff_eq_add.mp (hx e),
        show y.2 (R e) = _ from sub_eq_iff_eq_add.mp (hy e)]
    linear_combination hc (y.2 e * (s e.1 * x.1 e.1))
  simp only [testForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp_rw [step]
  rw [sum_add_distrib, sum_neg_distrib, sum_sub_distrib,
    Equiv.sum_comp R (fun e => x.2 e * y.2 e), sub_self, neg_zero, zero_add,
    Fintype.sum_prod_type]
  exact sum_eq_zero fun v _ => by rw [Fintype.sum_bool, CharTwo.add_self_eq_zero]

end RailBridge.Chords
