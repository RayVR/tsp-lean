import Mathlib

namespace RailBridge.Trail

/-- A pin is a vertex, a pair flag and a slot in the pair. -/
abbrev Pin (V : Type) := V × Bool × Bool

/-- A pin matching with six fixed pins, the stubs. -/
structure Ports (V : Type) where
  /-- The matching of the pins. -/
  rev : Equiv.Perm (Pin V)
  /-- The matching is an involution. -/
  invol : Function.Involutive rev
  /-- The six stubs. -/
  stub : Fin 6 ↪ Pin V
  /-- The fixed pins are the stubs. -/
  fixed : ∀ p, rev p = p ↔ ∃ i, stub i = p

namespace Ports

variable {V : Type} (G : Ports V)

private theorem two_eq_zero : (2 : ZMod 2) = 0 := by decide

/-- The bit functions that agree on matched pins and have even parity at each vertex. -/
def rows : Submodule (ZMod 2) (Pin V → ZMod 2) where
  carrier := {f | (∀ p, f (G.rev p) = f p) ∧ ∀ v,
    f (v, false, false) + f (v, false, true) + f (v, true, false) + f (v, true, true) = 0}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun p => ?_, fun v => ?_⟩
    · simp only [Pi.add_apply, hf p, hg p]
    · simp only [Pi.add_apply]
      linear_combination hf' v + hg' v
  zero_mem' := ⟨fun _ => rfl, fun _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨fun p => ?_, fun v => ?_⟩
    · simp only [Pi.smul_apply, hf p]
    · simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c * hf' v

theorem mem_rows {f : Pin V → ZMod 2} : f ∈ G.rows ↔ (∀ p, f (G.rev p) = f p) ∧ ∀ v,
    f (v, false, false) + f (v, false, true) + f (v, true, false) + f (v, true, true) = 0 :=
  Iff.rfl

theorem rev_eq (r : G.rows) (p : Pin V) : r.1 (G.rev p) = r.1 p :=
  (G.mem_rows.mp r.2).1 p

theorem vertex_sum (r : G.rows) (v : V) :
    r.1 (v, false, false) + r.1 (v, false, true) + r.1 (v, true, false) + r.1 (v, true, true)
      = 0 :=
  (G.mem_rows.mp r.2).2 v

/-- The six stub bits of a row. -/
def x : G.rows →ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun r j := r.1 (G.stub j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The sum of the two bits of the first pair at `v`. -/
def d (v : V) : G.rows →ₗ[ZMod 2] ZMod 2 where
  toFun r := r.1 (v, false, false) + r.1 (v, false, true)
  map_add' r s := by
    simp only [Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' c r := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The sum of the two bits in slot `false` at `v`. -/
def y (v : V) : G.rows →ₗ[ZMod 2] ZMod 2 where
  toFun r := r.1 (v, false, false) + r.1 (v, true, false)
  map_add' r s := by
    simp only [Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' c r := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem x_apply (r : G.rows) (j : Fin 6) : G.x r j = r.1 (G.stub j) := rfl

@[simp] theorem d_apply (v : V) (r : G.rows) :
    G.d v r = r.1 (v, false, false) + r.1 (v, false, true) := rfl

@[simp] theorem y_apply (v : V) (r : G.rows) :
    G.y v r = r.1 (v, false, false) + r.1 (v, true, false) := rfl

/-- The second pair gives the same value of `d`. -/
theorem d_eq (v : V) (r : G.rows) : G.d v r = r.1 (v, true, false) + r.1 (v, true, true) := by
  rw [d_apply]
  linear_combination G.vertex_sum r v - (r.1 (v, true, false) + r.1 (v, true, true)) * two_eq_zero

/-- The two bits in slot `true` give the same value of `y`. -/
theorem y_eq (v : V) (r : G.rows) : G.y v r = r.1 (v, false, true) + r.1 (v, true, true) := by
  rw [y_apply]
  linear_combination G.vertex_sum r v - (r.1 (v, false, true) + r.1 (v, true, true)) * two_eq_zero

variable [Fintype V]

/-- A sum on all pins is a sum on the vertices of the four local values. -/
theorem sum_pins (f : Pin V → ZMod 2) : ∑ p, f p =
    ∑ v, (f (v, false, false) + f (v, false, true) + f (v, true, false) + f (v, true, true)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- A sum of a function that agrees on matched pins is the sum on the six stubs. -/
theorem sum_eq_sum_stub (f : Pin V → ZMod 2) (hf : ∀ p, f (G.rev p) = f p) :
    ∑ p, f p = ∑ j, f (G.stub j) := by
  classical
  have hne : ∀ p ∈ (Finset.univ.map G.stub)ᶜ, G.rev p ≠ p := by
    intro p hp h
    obtain ⟨i, hi⟩ := (G.fixed p).mp h
    exact Finset.mem_compl.mp hp (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)
  have hmem : ∀ p ∈ (Finset.univ.map G.stub)ᶜ, G.rev p ∈ (Finset.univ.map G.stub)ᶜ := by
    intro p hp
    refine Finset.mem_compl.mpr fun hm => hne p hp ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hm
    have h := (G.fixed (G.rev p)).mpr ⟨i, hi⟩
    exact ((G.invol p).symm.trans h).symm
  have hfree : ∑ p ∈ (Finset.univ.map G.stub)ᶜ, f p = 0 :=
    Finset.sum_involution (fun p _ => G.rev p)
      (fun p _ => by
        show f p + f (G.rev p) = 0
        rw [hf p]
        linear_combination f p * two_eq_zero)
      (fun p hp _ => hne p hp) hmem (fun p _ => G.invol p)
  rw [← Finset.sum_add_sum_compl (Finset.univ.map G.stub) f, hfree, add_zero, Finset.sum_map]

/-- The pairing of two rows on the vertices is equal to the pairing on the stubs. -/
theorem pairing (r s : G.rows) :
    (∑ v, (G.d v r * G.y v s + G.y v r * G.d v s)) + (∑ j, G.x r j * G.x s j) = 0 := by
  have h1 : ∑ v, (G.d v r * G.y v s + G.y v r * G.d v s) = ∑ p : Pin V, r.1 p * s.1 p := by
    rw [sum_pins fun p => r.1 p * s.1 p]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [d_apply, y_apply]
    linear_combination (-(s.1 (v, true, true))) * G.vertex_sum r v +
      (r.1 (v, false, false) + r.1 (v, false, true) + r.1 (v, true, false)) * G.vertex_sum s v -
      (r.1 (v, false, true) * s.1 (v, false, true) +
        r.1 (v, true, false) * s.1 (v, true, false)) * two_eq_zero
  have h2 : ∑ p : Pin V, r.1 p * s.1 p = ∑ j, G.x r j * G.x s j :=
    G.sum_eq_sum_stub (fun p => r.1 p * s.1 p) fun p => by
      show r.1 (G.rev p) * s.1 (G.rev p) = r.1 p * s.1 p
      rw [G.rev_eq r p, G.rev_eq s p]
  rw [h1, h2]
  linear_combination (∑ j, G.x r j * G.x s j) * two_eq_zero

end Ports

end RailBridge.Trail

#print axioms RailBridge.Trail.Ports.pairing

namespace RailBridge.Trail

local notation "F" => ZMod 2

/-- A functional that is zero on the common kernel of the `d i` is a combination of the `d i`.

If `φ r = 0` for each row `r` with `d i r = 0` for all `i`, then coefficients `a` exist with
`φ r = ∑ i, a i * d i r` for each row `r`. -/
theorem exists_coeff {L V : Type*} [AddCommGroup L] [Module F L] [Fintype V]
    (d : V → L →ₗ[F] F) (φ : L →ₗ[F] F) (hφ : ∀ r : L, (∀ i, d i r = 0) → φ r = 0) :
    ∃ a : V → F, ∀ r : L, φ r = ∑ i, a i * d i r := by
  classical
  -- `φ` is zero on the kernel of `LinearMap.pi d`, thus `φ = g ∘ LinearMap.pi d` for some `g`.
  have hmem : φ ∈ LinearMap.range (LinearMap.pi d).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    refine (Submodule.mem_dualAnnihilator _).2 fun w hw => hφ w fun i => ?_
    have hi := congrFun (LinearMap.mem_ker.1 hw) i
    simpa using hi
  obtain ⟨g, hg⟩ := LinearMap.mem_range.1 hmem
  -- The values of `g` on the standard basis are the coefficients.
  refine ⟨fun i => g (fun j => if i = j then 1 else 0), fun r => ?_⟩
  have h1 : φ r = g (LinearMap.pi d r) := (LinearMap.congr_fun hg r).symm
  rw [h1, LinearMap.pi_apply_eq_sum_univ g (LinearMap.pi d r)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.pi_apply, smul_eq_mul]
  exact mul_comm _ _

/-- Existence of a switch at `v`, with symmetric influences.

Let `x` be the boundary word and let `d`, `y` be the families of functionals on the row
module `L`. The hypothesis `H` is the full orthogonality condition: each relation between the
functionals comes from a row. If `y v` is zero on the common kernel of the `d i`, then a row `s`
exists with zero boundary word and `d i s = 1` only for `i = v`. The row `s` also gives the
expansion `y v r = ∑ i, y i s * d i r`. -/
theorem exists_switch {L V K : Type*} [AddCommGroup L] [Module F L]
    [Fintype V] [DecidableEq V] [Fintype K]
    (x : L →ₗ[F] (K → F)) (d y : V → L →ₗ[F] F)
    (H : ∀ (a b : V → F) (c : K → F),
      (∀ r : L, (∑ i, (a i * d i r + b i * y i r)) + ∑ j, c j * x r j = 0) →
        ∃ s : L, x s = c ∧ (∀ i, d i s = b i) ∧ ∀ i, y i s = a i)
    (v : V) (hv : ∀ r : L, (∀ i, d i r = 0) → y v r = 0) :
    ∃ s : L, x s = 0 ∧ (∀ i, d i s = if i = v then 1 else 0) ∧
      ∀ r : L, y v r = ∑ i, y i s * d i r := by
  -- `y v = ∑ i, a i * d i`.
  obtain ⟨a, ha⟩ := exists_coeff d (y v) hv
  -- The relation `∑ i, a i * d i + y v = 0` holds because the characteristic is two.
  have hH : ∀ r : L,
      (∑ i, (a i * d i r + (if i = v then (1 : F) else 0) * y i r)) +
        ∑ j, (0 : K → F) j * x r j = 0 := by
    intro r
    have h2 : ∑ i, (if i = v then (1 : F) else 0) * y i r = y v r := by simp
    have h3 : ∑ j, (0 : K → F) j * x r j = 0 := by simp
    rw [Finset.sum_add_distrib, h2, ← ha r, h3, add_zero]
    exact CharTwo.add_self_eq_zero (y v r)
  obtain ⟨s, hx, hd, hys⟩ := H a (fun i => if i = v then 1 else 0) 0 hH
  exact ⟨s, hx, hd, fun r => (ha r).trans
    (Finset.sum_congr rfl fun i _ => congrArg (· * d i r) (hys i).symm)⟩

/-- The boundary words of the common kernel of the `d i` contain their orthogonal complement.

Let `U` be the set of the words `x r` with `d i r = 0` for all `i`. If `z` is orthogonal to
each word of `U`, then `z` is in `U`: a row `k` exists with `d i k = 0` for all `i` and
`x k = z`. -/
theorem exists_kernel_row_of_orthogonal {L V K : Type*} [AddCommGroup L] [Module F L]
    [Fintype V] [Fintype K]
    (x : L →ₗ[F] (K → F)) (d y : V → L →ₗ[F] F)
    (H : ∀ (a b : V → F) (c : K → F),
      (∀ r : L, (∑ i, (a i * d i r + b i * y i r)) + ∑ j, c j * x r j = 0) →
        ∃ s : L, x s = c ∧ (∀ i, d i s = b i) ∧ ∀ i, y i s = a i)
    (z : K → F) (hz : ∀ r : L, (∀ i, d i r = 0) → ∑ j, z j * x r j = 0) :
    ∃ k : L, (∀ i, d i k = 0) ∧ x k = z := by
  -- The functional `r ↦ ∑ j, z j * x r j` is zero on the common kernel of the `d i`.
  have hφ : ∀ r : L,
      (∑ j, z j • (LinearMap.proj j : (K → F) →ₗ[F] F).comp x) r = ∑ j, z j * x r j :=
    fun r => by simp
  -- Thus `∑ j, z j * x r j = ∑ i, a i * d i r`.
  obtain ⟨a, ha⟩ := exists_coeff d (∑ j, z j • (LinearMap.proj j : (K → F) →ₗ[F] F).comp x)
    fun r hr => (hφ r).trans (hz r hr)
  -- The relation with `b = 0` and `c = z` holds because the characteristic is two.
  have hH : ∀ r : L,
      (∑ i, (a i * d i r + (0 : V → F) i * y i r)) + ∑ j, z j * x r j = 0 := by
    intro r
    have h0 : ∑ i, (a i * d i r + (0 : V → F) i * y i r) = ∑ i, a i * d i r :=
      Finset.sum_congr rfl fun i _ => by simp
    have e : ∑ j, z j * x r j = ∑ i, a i * d i r := (hφ r).symm.trans (ha r)
    rw [h0, e]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨k, hx, hd, -⟩ := H a 0 z hH
  exact ⟨k, fun i => hd i, hx⟩

#print axioms exists_coeff
#print axioms exists_switch
#print axioms exists_kernel_row_of_orthogonal

end RailBridge.Trail

namespace RailBridge.Trail

namespace Ports

variable {V : Type} (G : Ports V)

private theorem two_zero : (2 : ZMod 2) = 0 := by decide

private theorem combine {X C P Q R S P' R' T : ZMod 2} (h1 : X + C = P + Q) (h2 : P = P')
    (h3 : R = R') (h4 : Q = R + S) (h5 : T = X + P' + R' + S) : T = C := by
  linear_combination h5 + h1 + h2 + h4 + h3 + (P' + R' + S - C) * two_zero

/-- The value of a bit function at one pin. -/
def pinEval (p : Pin V) : (Pin V → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj p

@[simp] theorem pinEval_apply (p : Pin V) (f : Pin V → ZMod 2) : pinEval p f = f p := rfl

/-- The relations of `rows`: the vertex parities and the matched pin pairs. -/
def relation : V ⊕ Pin V → (Pin V → ZMod 2) →ₗ[ZMod 2] ZMod 2
  | Sum.inl v => pinEval (v, false, false) + pinEval (v, false, true) +
      pinEval (v, true, false) + pinEval (v, true, true)
  | Sum.inr p => pinEval (G.rev p) + pinEval p

@[simp] theorem relation_inl (v : V) (f : Pin V → ZMod 2) : G.relation (Sum.inl v) f =
    f (v, false, false) + f (v, false, true) + f (v, true, false) + f (v, true, true) := rfl

@[simp] theorem relation_inr (p : Pin V) (f : Pin V → ZMod 2) :
    G.relation (Sum.inr p) f = f (G.rev p) + f p := rfl

/-- The pin coefficients of `∑ i, (a i * d i + b i * y i)`. -/
def pinCoeff (a b : V → ZMod 2) : Pin V → ZMod 2
  | (v, false, false) => a v + b v
  | (v, false, true) => a v
  | (v, true, false) => b v
  | (_, true, true) => 0

variable [Fintype V]

/-- The functional with pin coefficients `h` and stub coefficients `c`. -/
def pinFunctional (h : Pin V → ZMod 2) (c : Fin 6 → ZMod 2) :
    (Pin V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ p, h p • pinEval p + ∑ j, c j • pinEval (G.stub j)

theorem pinFunctional_apply (h : Pin V → ZMod 2) (c : Fin 6 → ZMod 2) (f : Pin V → ZMod 2) :
    G.pinFunctional h c f = ∑ p, h p * f p + ∑ j, c j * f (G.stub j) := by
  simp only [pinFunctional, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    pinEval_apply, smul_eq_mul]

/-- A functional that is zero on `rows` has vertex multipliers `A` and pin multipliers `B`. -/
theorem exists_pin_coeff (h : Pin V → ZMod 2) (c : Fin 6 → ZMod 2)
    (hz : ∀ r : G.rows, ∑ p, h p * r.1 p + ∑ j, c j * r.1 (G.stub j) = 0) :
    ∃ (A : V → ZMod 2) (B : Pin V → ZMod 2), ∀ f : Pin V → ZMod 2,
      ∑ p, (h p + A p.1 + B (G.rev p) + B p) * f p = ∑ j, c j * f (G.stub j) := by
  have hφ : ∀ f : Pin V → ZMod 2, (∀ i, G.relation i f = 0) → G.pinFunctional h c f = 0 := by
    intro f hf
    have h1 : ∀ p, f (G.rev p) = f p := fun p => by
      have e : f (G.rev p) + f p = 0 := hf (Sum.inr p)
      linear_combination e - f p * two_zero
    have hmem : f ∈ G.rows := G.mem_rows.mpr ⟨h1, fun v => hf (Sum.inl v)⟩
    rw [pinFunctional_apply]
    exact hz ⟨f, hmem⟩
  obtain ⟨k, hk⟩ := exists_coeff G.relation (G.pinFunctional h c) hφ
  refine ⟨fun v => k (Sum.inl v), fun p => k (Sum.inr p), fun f => ?_⟩
  have e0 := hk f
  rw [pinFunctional_apply, Fintype.sum_sum_type] at e0
  simp only [relation_inl, relation_inr] at e0
  have e1 : ∑ v, k (Sum.inl v) *
      (f (v, false, false) + f (v, false, true) + f (v, true, false) + f (v, true, true)) =
      ∑ p : Pin V, k (Sum.inl p.1) * f p := by
    rw [sum_pins fun p => k (Sum.inl p.1) * f p]
    refine Finset.sum_congr rfl fun v _ => ?_
    show k (Sum.inl v) *
      (f (v, false, false) + f (v, false, true) + f (v, true, false) + f (v, true, true)) =
      k (Sum.inl v) * f (v, false, false) + k (Sum.inl v) * f (v, false, true) +
        k (Sum.inl v) * f (v, true, false) + k (Sum.inl v) * f (v, true, true)
    ring
  have e2 : ∑ p, k (Sum.inr p) * f (G.rev p) = ∑ p, k (Sum.inr (G.rev p)) * f p := by
    rw [← Equiv.sum_comp G.rev fun p => k (Sum.inr (G.rev p)) * f p]
    refine Finset.sum_congr rfl fun p _ => ?_
    show k (Sum.inr p) * f (G.rev p) = k (Sum.inr (G.rev (G.rev p))) * f (G.rev p)
    rw [G.invol p]
  have e4 : ∑ p, k (Sum.inr p) * (f (G.rev p) + f p) =
      ∑ p, k (Sum.inr p) * f (G.rev p) + ∑ p, k (Sum.inr p) * f p := by
    simp only [mul_add, Finset.sum_add_distrib]
  have e3 : ∑ p, (h p + k (Sum.inl p.1) + k (Sum.inr (G.rev p)) + k (Sum.inr p)) * f p =
      ∑ p, h p * f p + ∑ p : Pin V, k (Sum.inl p.1) * f p +
        ∑ p, k (Sum.inr (G.rev p)) * f p + ∑ p, k (Sum.inr p) * f p := by
    simp only [add_mul, Finset.sum_add_distrib]
  exact combine e0 e1 e2 e4 e3

/-- Pin coefficients that give a stub functional are `c` on the stubs and zero on other pins. -/
theorem eq_stub_of_sum (g : Pin V → ZMod 2) (c : Fin 6 → ZMod 2)
    (hg : ∀ f : Pin V → ZMod 2, ∑ p, g p * f p = ∑ j, c j * f (G.stub j)) :
    (∀ j, g (G.stub j) = c j) ∧ ∀ q, (∀ j, G.stub j ≠ q) → g q = 0 := by
  classical
  have hs : ∀ q, g q = ∑ j, c j * (Pi.single q (1 : ZMod 2) : Pin V → ZMod 2) (G.stub j) := by
    intro q
    rw [← hg (Pi.single q 1), Finset.sum_eq_single q]
    · rw [Pi.single_apply, if_pos rfl, mul_one]
    · intro p _ hp
      rw [Pi.single_apply, if_neg hp, mul_zero]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  refine ⟨fun j => ?_, fun q hq => ?_⟩
  · rw [hs (G.stub j), Finset.sum_eq_single j]
    · rw [Pi.single_apply, if_pos rfl, mul_one]
    · intro i _ hi
      have hne : G.stub i ≠ G.stub j := fun e => hi (G.stub.injective e)
      rw [Pi.single_apply, if_neg hne, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [hs q]
    exact Finset.sum_eq_zero fun j _ => by rw [Pi.single_apply, if_neg (hq j), mul_zero]

/-- The converse of `pairing`: a functional that is zero on `rows` comes from a row. -/
theorem exists_row (a b : V → ZMod 2) (c : Fin 6 → ZMod 2)
    (h : ∀ r : G.rows, (∑ i, (a i * G.d i r + b i * G.y i r)) + ∑ j, c j * G.x r j = 0) :
    ∃ s : G.rows, G.x s = c ∧ (∀ i, G.d i s = b i) ∧ ∀ i, G.y i s = a i := by
  have hz : ∀ r : G.rows, ∑ p, pinCoeff a b p * r.1 p + ∑ j, c j * r.1 (G.stub j) = 0 := by
    intro r
    have e : ∑ p, pinCoeff a b p * r.1 p = ∑ i, (a i * G.d i r + b i * G.y i r) := by
      rw [sum_pins fun p => pinCoeff a b p * r.1 p]
      refine Finset.sum_congr rfl fun v _ => ?_
      show (a v + b v) * r.1 (v, false, false) + a v * r.1 (v, false, true) +
          b v * r.1 (v, true, false) + 0 * r.1 (v, true, true) =
        a v * (r.1 (v, false, false) + r.1 (v, false, true)) +
          b v * (r.1 (v, false, false) + r.1 (v, true, false))
      ring
    rw [e]
    exact h r
  obtain ⟨A, B, hg⟩ := G.exists_pin_coeff (pinCoeff a b) c hz
  obtain ⟨hstub, hnon⟩ :
      (∀ j, pinCoeff a b (G.stub j) + A (G.stub j).1 + B (G.rev (G.stub j)) + B (G.stub j)
        = c j) ∧
      ∀ q, (∀ j, G.stub j ≠ q) → pinCoeff a b q + A q.1 + B (G.rev q) + B q = 0 :=
    G.eq_stub_of_sum (fun p => pinCoeff a b p + A p.1 + B (G.rev p) + B p) c hg
  have hinv : ∀ p, pinCoeff a b (G.rev p) + A (G.rev p).1 = pinCoeff a b p + A p.1 := by
    intro p
    by_cases hp : G.rev p = p
    · rw [hp]
    · have h1 : ∀ j, G.stub j ≠ p := fun j e => hp ((G.fixed p).mpr ⟨j, e⟩)
      have h2 : ∀ j, G.stub j ≠ G.rev p := fun j e =>
        hp (((G.fixed (G.rev p)).mpr ⟨j, e⟩).symm.trans (G.invol p))
      have e := (hnon (G.rev p) h2).trans (hnon p h1).symm
      rw [G.invol p] at e
      linear_combination e
  have hmem : (fun p => pinCoeff a b p + A p.1) ∈ G.rows := G.mem_rows.mpr ⟨hinv, fun v => by
    show (a v + b v + A v) + (a v + A v) + (b v + A v) + (0 + A v) = 0
    linear_combination (a v + b v + 2 * A v) * two_zero⟩
  refine ⟨⟨_, hmem⟩, funext fun j => ?_, fun i => ?_, fun i => ?_⟩
  · show pinCoeff a b (G.stub j) + A (G.stub j).1 = c j
    have e := hstub j
    rw [(G.fixed (G.stub j)).mpr ⟨j, rfl⟩] at e
    linear_combination e - B (G.stub j) * two_zero
  · show (a i + b i + A i) + (a i + A i) = b i
    linear_combination (a i + A i) * two_zero
  · show (a i + b i + A i) + (b i + A i) = a i
    linear_combination (b i + A i) * two_zero

end Ports

end RailBridge.Trail

#print axioms RailBridge.Trail.Ports.exists_row
