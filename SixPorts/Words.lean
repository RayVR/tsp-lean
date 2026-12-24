import SixPorts.Switches

/-!
# Translation by the common kernel

`T.draw r w` is the reset of the row `r` plus an element of the common kernel of the
marked comparisons. At a site that is not active, a translation by a kernel element
makes the payoff sums of the two unmarked comparisons nonnegative.
-/

namespace RailBridge.Trail

noncomputable section

variable {L V K : Type} [AddCommGroup L] [Module (ZMod 2) L]

/-- The common kernel of the marked comparisons. -/
def commonKernel (d : V → L →ₗ[ZMod 2] ZMod 2) : Submodule (ZMod 2) L :=
  LinearMap.ker (LinearMap.pi d)

theorem mem_commonKernel {d : V → L →ₗ[ZMod 2] ZMod 2} {r : L} :
    r ∈ commonKernel d ↔ ∀ i, d i r = 0 := by
  rw [commonKernel, LinearMap.mem_ker]
  constructor
  · intro h i
    have hi := congrFun h i
    simpa using hi
  · intro h
    funext i
    simpa using h i

private theorem one_of_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

/-- The payoffs of a bit and of its complement have sum one. -/
theorem zeroPay_add_flip (a : ZMod 2) : zeroPay a + zeroPay (a + 1) = 1 := by
  have ha : a = 0 ∨ a = 1 := by
    revert a
    decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ha with rfl | rfl
  · rw [zero_add, zeroPay_zero, zeroPay_one]
    norm_num
  · rw [h11, zeroPay_one, zeroPay_zero]
    norm_num

open scoped Classical

variable [DecidableEq V]

namespace Switches

variable {x : L →ₗ[ZMod 2] (K → ZMod 2)} {d y : V → L →ₗ[ZMod 2] ZMod 2}
variable (T : Switches x d y)

/-- The reset of `r` with the free coordinates `w.1`, plus the kernel element `w.2`. -/
def draw (r : L) (w : (V → Fin 3) × ↥(commonKernel d)) : L :=
  T.reset r w.1 + w.2.val

theorem draw_boundary (r : L) (w : (V → Fin 3) × ↥(commonKernel d)) :
    x (T.draw r w) = x r + x w.2.val := by
  unfold draw
  rw [map_add, T.reset_boundary]

theorem draw_d (r : L) (w : (V → Fin 3) × ↥(commonKernel d)) (i : V) :
    d i (T.draw r w) = d i (T.reset r w.1) := by
  have h : d i w.2.val = 0 := mem_commonKernel.1 w.2.2 i
  unfold draw
  rw [map_add, h, add_zero]

theorem draw_y (r : L) (w : (V → Fin 3) × ↥(commonKernel d)) {i : V}
    (hi : i ∈ T.active) : y i (T.draw r w) = y i (T.reset r w.1) := by
  have h : y i w.2.val = 0 := (T.ker i).1 hi w.2.val (mem_commonKernel.1 w.2.2)
  unfold draw
  rw [map_add, h, add_zero]

/-- A site that is not active has a kernel element on which `y i` is one. -/
theorem exists_kernel_one {i : V} (hi : i ∉ T.active) :
    ∃ q : ↥(commonKernel d), y i q.val = 1 := by
  have h := (not_congr (T.ker i)).1 hi
  push_neg at h
  obtain ⟨q, hq0, hq1⟩ := h
  exact ⟨⟨q, mem_commonKernel.2 hq0⟩, one_of_ne_zero _ hq1⟩

/-- If a linear map `f` is one on a kernel element, its payoff sum over all draws is
nonnegative. -/
theorem sum_draw_nonneg [Fintype V] [Fintype L] (r : L) (f : L →ₗ[ZMod 2] ZMod 2)
    (q : ↥(commonKernel d)) (hq : f q.val = 1) :
    0 ≤ ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (f (T.draw r w)) := by
  have hshift : ∀ w : (V → Fin 3) × ↥(commonKernel d),
      f (T.draw r (w.1, w.2 + q)) = f (T.draw r w) + 1 := by
    intro w
    show f (T.reset r w.1 + (w.2 + q).val) = f (T.reset r w.1 + w.2.val) + 1
    rw [Submodule.coe_add, ← add_assoc, map_add, hq]
  have hS : ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (f (T.draw r w))
      = ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (f (T.draw r w) + 1) :=
    calc ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (f (T.draw r w))
        = ∑ w : (V → Fin 3) × ↥(commonKernel d),
            zeroPay (f (T.draw r (w.1, w.2 + q))) :=
          (Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (V → Fin 3)) (Equiv.addRight q))
            (fun w => zeroPay (f (T.draw r w)))).symm
      _ = ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (f (T.draw r w) + 1) :=
          Finset.sum_congr rfl fun w _ => by rw [hshift w]
  have hsum : ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (f (T.draw r w))
      + ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (f (T.draw r w) + 1)
      = ∑ _w : (V → Fin 3) × ↥(commonKernel d), (1 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => zeroPay_add_flip _
  have hpos : (0 : ℝ) ≤ ∑ _w : (V → Fin 3) × ↥(commonKernel d), (1 : ℝ) :=
    Finset.sum_nonneg fun _ _ => zero_le_one
  linarith [hS, hsum, hpos]

/-- At a site that is not active, the payoff sum of `y i` is nonnegative. -/
theorem sum_y_draw_nonneg [Fintype V] [Fintype L] (r : L) {i : V} (hi : i ∉ T.active) :
    0 ≤ ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (y i (T.draw r w)) := by
  obtain ⟨q, hq⟩ := T.exists_kernel_one hi
  exact T.sum_draw_nonneg r (y i) q hq

/-- At a site that is not active, the payoff sum of `y i + d i` is nonnegative. -/
theorem sum_other_draw_nonneg [Fintype V] [Fintype L] (r : L) {i : V}
    (hi : i ∉ T.active) :
    0 ≤ ∑ w : (V → Fin 3) × ↥(commonKernel d),
      zeroPay (y i (T.draw r w) + d i (T.draw r w)) := by
  obtain ⟨q, hq⟩ := T.exists_kernel_one hi
  have hq' : (y i + d i) q.val = 1 := by
    rw [LinearMap.add_apply, hq, mem_commonKernel.1 q.2 i, add_zero]
  have h := T.sum_draw_nonneg r (y i + d i) q hq'
  simpa only [LinearMap.add_apply] using h

end Switches

end

end RailBridge.Trail

#print axioms RailBridge.Trail.mem_commonKernel
#print axioms RailBridge.Trail.Switches.draw_boundary
#print axioms RailBridge.Trail.Switches.draw_d
#print axioms RailBridge.Trail.Switches.draw_y
#print axioms RailBridge.Trail.Switches.sum_y_draw_nonneg
#print axioms RailBridge.Trail.Switches.sum_other_draw_nonneg

namespace RailBridge.Trail

local notation "F" => ZMod 2

/-- The coordinates of a functional on `Fin 6 → F`: its values on the six unit vectors. -/
def dualCoord : Module.Dual F (Fin 6 → F) →ₗ[F] (Fin 6 → F) where
  toFun φ i := φ (fun j => if i = j then 1 else 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A subspace of `Fin 6 → F` that contains its orthogonal complement has dimension at least 3.

The functionals that are zero on `U` have dimension `6 - dim U`. Their coordinate vectors are
orthogonal to `U`, thus they are in `U`. This gives `6 - dim U ≤ dim U`. -/
theorem six_le_finrank_add_three (U : Submodule F (Fin 6 → F))
    (h : ∀ z : Fin 6 → F, (∀ u ∈ U, ∑ i, z i * u i = 0) → z ∈ U) :
    6 ≤ Module.finrank F U + 3 := by
  -- A functional is given by its coordinates.
  have hinj : Function.Injective dualCoord := by
    intro φ ψ hφψ
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.pi_apply_eq_sum_univ φ u, LinearMap.pi_apply_eq_sum_univ ψ u]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : φ (fun j => if i = j then 1 else 0) = ψ (fun j => if i = j then 1 else 0) :=
      congrFun hφψ i
    rw [hi]
  -- The coordinates of a functional that is zero on `U` are orthogonal to `U`.
  have hmap : U.dualAnnihilator.map dualCoord ≤ U := by
    rintro _ ⟨φ, hφ, rfl⟩
    refine h _ fun u hu => ?_
    have h0 : φ u = 0 := (Submodule.mem_dualAnnihilator φ).1 (SetLike.mem_coe.1 hφ) u hu
    rw [LinearMap.pi_apply_eq_sum_univ φ u] at h0
    have e : ∑ i, dualCoord φ i * u i = ∑ i, u i • φ (fun j => if i = j then 1 else 0) :=
      Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; exact mul_comm _ _
    exact e.trans h0
  have hle : Module.finrank F U.dualAnnihilator ≤ Module.finrank F U :=
    (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective dualCoord hinj U.dualAnnihilator)).trans_le
      (Submodule.finrank_mono hmap)
  have hsum : Module.finrank F U + Module.finrank F U.dualAnnihilator = 6 :=
    (Subspace.finrank_add_finrank_dualAnnihilator_eq U).trans (by simp)
  omega

/-- A subspace of codimension at most `n` and at most `n` unit vectors span `Fin 6 → F`.

The proof is an induction on `n`. If `W` is not the full space, some unit vector is not in `W`.
The addition of that vector to `W` increases the dimension. -/
theorem exists_coord_sup_eq_top (n : ℕ) :
    ∀ W : Submodule F (Fin 6 → F), 6 ≤ Module.finrank F W + n →
      ∃ S : Finset (Fin 6), S.card ≤ n ∧
        W ⊔ Submodule.span F
          ((fun i : Fin 6 => (Pi.single i 1 : Fin 6 → F)) '' (S : Set (Fin 6))) = ⊤ := by
  have h6 : Module.finrank F (Fin 6 → F) = 6 := by simp
  induction n with
  | zero =>
    intro W hW
    have hW' : W = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le W) (h6.le.trans (by omega)))
    exact ⟨∅, by simp, by simp [hW']⟩
  | succ n ih =>
    intro W hW
    by_cases hT : W = ⊤
    · exact ⟨∅, by simp, by simp [hT]⟩
    · -- The unit vectors span the space, thus one of them is not in `W`.
      obtain ⟨i, hi⟩ : ∃ i : Fin 6, (Pi.single i 1 : Fin 6 → F) ∉ W := by
        by_contra hcon
        push_neg at hcon
        apply hT
        rw [eq_top_iff, ← (Pi.basisFun F (Fin 6)).span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        simpa using hcon i
      have hlt : W < W ⊔ Submodule.span F {(Pi.single i 1 : Fin 6 → F)} := by
        refine lt_of_le_of_ne le_sup_left fun heq => hi ?_
        rw [heq]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have hfin := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨S, hS, hSW⟩ :=
        ih (W ⊔ Submodule.span F {(Pi.single i 1 : Fin 6 → F)}) (by omega)
      refine ⟨insert i S, ?_, ?_⟩
      · have hc := Finset.card_insert_le i S
        omega
      · rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ← sup_assoc]
        exact hSW

/-- Three coordinates are pivots modulo a subspace that contains its orthogonal complement.

If `U` contains each word that is orthogonal to `U`, then three positions `t 0`, `t 1`, `t 2`
exist such that each word is equal, modulo `U`, to a word with support in these positions. -/
theorem exists_three_pivots (U : Submodule F (Fin 6 → F))
    (h : ∀ z : Fin 6 → F, (∀ u ∈ U, ∑ i, z i * u i = 0) → z ∈ U) :
    ∃ t : Fin 3 ↪ Fin 6, ∀ z : Fin 6 → F, ∃ w : Fin 3 → F,
      z - ∑ i, Pi.single (t i) (w i) ∈ U := by
  -- At most three unit vectors and `U` span the space, because `6 ≤ dim U + 3`.
  obtain ⟨S, hS, hSU⟩ := exists_coord_sup_eq_top 3 U (six_le_finrank_add_three U h)
  -- Add positions until the set has exactly three positions, and number them.
  obtain ⟨T, hST, -, hT⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS (by simp)
  obtain ⟨t, ht⟩ : ∃ t : Fin 3 ↪ Fin 6, ∀ i ∈ T, ∃ j, t j = i := by
    refine ⟨(T.orderEmbOfFin hT).toEmbedding, fun i hi => ?_⟩
    have hr : i ∈ Set.range (T.orderEmbOfFin hT) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 hi
    exact hr
  -- The linear map `w ↦ ∑ j, Pi.single (t j) (w j)`.
  obtain ⟨G, hG⟩ : ∃ G : (Fin 3 → F) →ₗ[F] (Fin 6 → F),
      ∀ w, G w = ∑ j, Pi.single (t j) (w j) :=
    ⟨∑ j, (LinearMap.single F (fun _ : Fin 6 => F) (t j)).comp
        (LinearMap.proj j : (Fin 3 → F) →ₗ[F] F),
      fun w => by simp [LinearMap.sum_apply]⟩
  -- This map sends the unit vector at `j0` to the unit vector at `t j0`.
  have key : ∀ j0 : Fin 3,
      ∑ j, (Pi.single (t j) ((Pi.single j0 1 : Fin 3 → F) j) : Fin 6 → F) =
        Pi.single (t j0) 1 := by
    intro j0
    refine (Finset.sum_eq_single j0 (fun j _ hj => ?_)
      (fun hj => absurd (Finset.mem_univ j0) hj)).trans ?_
    · show Pi.single (t j) ((Pi.single j0 1 : Fin 3 → F) j) = (0 : Fin 6 → F)
      rw [Pi.single_eq_of_ne hj, Pi.single_zero]
    · show Pi.single (t j0) ((Pi.single j0 1 : Fin 3 → F) j0) =
        (Pi.single (t j0) 1 : Fin 6 → F)
      rw [Pi.single_eq_same]
  -- Thus the range of the map contains the selected unit vectors.
  have hR : Submodule.span F
      ((fun i : Fin 6 => (Pi.single i 1 : Fin 6 → F)) '' (S : Set (Fin 6))) ≤
        LinearMap.range G := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j0, rfl⟩ := ht i (hST (Finset.mem_coe.1 hi))
    exact LinearMap.mem_range.2 ⟨Pi.single j0 1, (hG _).trans (key j0)⟩
  -- Each word is the sum of a word of `U` and a word of the range.
  refine ⟨t, fun z => ?_⟩
  have hz : z ∈ U ⊔ LinearMap.range G := by
    have htop : U ⊔ LinearMap.range G = ⊤ :=
      eq_top_iff.2 (hSU.ge.trans (sup_le_sup_left hR U))
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hc
  refine ⟨w, ?_⟩
  rw [← hG w, add_sub_cancel_right]
  exact hu

#print axioms six_le_finrank_add_three
#print axioms exists_coord_sup_eq_top
#print axioms exists_three_pivots

end RailBridge.Trail

namespace RailBridge.Trail

/-- A word of length `n` over `ZMod 2`. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The word of length 6 that has the letters of `w` at the positions `t 0`, `t 1`, `t 2`
and zero at the other positions. -/
def place (t : Fin 3 ↪ Fin 6) (w : Word 3) : Word 6 :=
  ∑ i, Pi.single (t i) (w i)

theorem place_add (t : Fin 3 ↪ Fin 6) (v w : Word 3) :
    place t (v + w) = place t v + place t w := by
  simp [place, Pi.single_add, Finset.sum_add_distrib]

theorem place_zero (t : Fin 3 ↪ Fin 6) : place t 0 = 0 := by
  simp [place]

/-- The sum of the letters of `place t w` is the sum of the letters of `w`. -/
theorem sum_place (t : Fin 3 ↪ Fin 6) (w : Word 3) : ∑ k, place t w k = ∑ i, w i := by
  simp only [place, Finset.sum_apply]
  -- Change the sequence of the two sums. Each unit word has one letter that is not zero.
  rw [Finset.sum_comm]
  simp

/-- Three positions give each even boundary word, modulo the words of the common kernel.

Let `x` be the boundary word with 6 positions, with `∑ j, x r j = 0` for each row `r`. Let `H`
be the full orthogonality condition. Then three positions `t` exist such that each even word
`z` is equal to `place t w + x k`, where `w` is an even word of length 3 and `k` is a row of
the common kernel of the `d i`. -/
theorem exists_pivot_span {L V : Type} [AddCommGroup L] [Module (ZMod 2) L] [Fintype V]
    (x : L →ₗ[ZMod 2] (Fin 6 → ZMod 2)) (d y : V → L →ₗ[ZMod 2] ZMod 2)
    (H : ∀ (a b : V → ZMod 2) (c : Fin 6 → ZMod 2),
      (∀ r : L, (∑ i, (a i * d i r + b i * y i r)) + ∑ j, c j * x r j = 0) →
        ∃ s : L, x s = c ∧ (∀ i, d i s = b i) ∧ ∀ i, y i s = a i)
    (he : ∀ r : L, ∑ j, x r j = 0) :
    ∃ t : Fin 3 ↪ Fin 6, ∀ z : Word 6, ∑ i, z i = 0 →
      ∃ (w : Word 3) (k : ↥(commonKernel d)), (∑ i, w i = 0) ∧ z = place t w + x k.val := by
  -- `U` is the set of the boundary words of the common kernel. It contains its orthogonal.
  have hU : ∀ z : Fin 6 → ZMod 2,
      (∀ u ∈ Submodule.map x (commonKernel d), ∑ i, z i * u i = 0) →
        z ∈ Submodule.map x (commonKernel d) := by
    intro z hz
    obtain ⟨k, hk, hxk⟩ := exists_kernel_row_of_orthogonal x d y H z
      fun r hr => hz (x r) (Submodule.mem_map_of_mem (mem_commonKernel.2 hr))
    exact Submodule.mem_map.2 ⟨k, mem_commonKernel.2 hk, hxk⟩
  -- Thus three positions are pivots modulo `U`.
  obtain ⟨t, ht⟩ := exists_three_pivots (Submodule.map x (commonKernel d)) hU
  refine ⟨t, fun z hz => ?_⟩
  obtain ⟨w, hw⟩ := ht z
  have hw' : z - place t w ∈ Submodule.map x (commonKernel d) := hw
  obtain ⟨k, hk, hxk⟩ := Submodule.mem_map.1 hw'
  have hzeq : z = place t w + x k := by
    rw [hxk]
    abel
  -- The words `z` and `x k` are even, thus `w` is even.
  have e : ∑ i, z i = ∑ i, place t w i + ∑ i, x k i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun hzeq i
  rw [hz, sum_place, he k, add_zero] at e
  exact ⟨w, ⟨k, hk⟩, e.symm, hzeq⟩

#print axioms place_add
#print axioms place_zero
#print axioms sum_place
#print axioms exists_pivot_span

end RailBridge.Trail

/-!
# Boundary words of the rows

Scope: two results on the boundary word `G.x r` of a row `r`.

* `x_even`: each boundary word has sum zero. The proof uses `G.pairing r r`.
* `mass_eq`: if a weighted family of rows is invariant under each shift by a word with sum
  zero, each word with sum zero has the weight `1 / 32`. There are 32 such words of length 6.
-/

namespace RailBridge.Trail.Ports

/-- The boundary word of a row has sum zero. -/
theorem x_even {V : Type} [Fintype V] (G : Ports V) (r : G.rows) : ∑ j, G.x r j = 0 := by
  have h := G.pairing r r
  have h1 : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
  have h2 : ∀ a : ZMod 2, a * a = a := by decide
  simpa only [h1, h2, Finset.sum_const_zero, zero_add] using h

/-- There are 32 words of length 6 with sum zero. -/
private theorem even_card :
    (Finset.filter (fun w : Word 6 => ∑ i, w i = 0) Finset.univ).card = 32 := by
  decide +kernel

/-- Each word with sum zero has the weight `1 / 32` in a shift-invariant family of rows.

`μ` gives the weights, with sum 1. `S` gives the rows. `hshift` says that a shift of all
boundary words by a word with sum zero does not change a weighted sum. -/
theorem mass_eq {V : Type} [Fintype V] (G : Ports V) {I : Type} [Fintype I]
    (μ : I → ℝ) (hμ : ∑ i, μ i = 1) (S : I → G.rows)
    (hshift : ∀ z : Word 6, (∑ i, z i) = 0 → ∀ f : Word 6 → ℝ,
      (∑ j, μ j * f (G.x (S j) + z)) = ∑ j, μ j * f (G.x (S j)))
    (z : Word 6) (hz : (∑ i, z i) = 0) :
    ∑ j, (if G.x (S j) = z then μ j else 0) = 1 / 32 := by
  -- The weight of a word with sum zero is the weight of the zero word.
  have hconst : ∀ w : Word 6, (∑ i, w i) = 0 →
      (∑ j, if G.x (S j) = w then μ j else 0) = ∑ j, if G.x (S j) = 0 then μ j else 0 := by
    intro w hw
    have h : (∑ j, μ j * (if G.x (S j) + w = w then (1 : ℝ) else 0)) =
        ∑ j, μ j * (if G.x (S j) = w then (1 : ℝ) else 0) :=
      hshift w hw (fun u => if u = w then 1 else 0)
    have h1 : (∑ j, if G.x (S j) = w then μ j else 0) =
        ∑ j, μ j * (if G.x (S j) = w then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have h2 : (∑ j, if G.x (S j) = 0 then μ j else 0) =
        ∑ j, μ j * (if G.x (S j) + w = w then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j _ => by
        by_cases h0 : G.x (S j) = 0
        · have hc : G.x (S j) + w = w := by rw [h0, zero_add]
          rw [if_pos h0, if_pos hc, mul_one]
        · have hc : ¬(G.x (S j) + w = w) := fun h' =>
            h0 (add_right_cancel (h'.trans (zero_add w).symm))
          rw [if_neg h0, if_neg hc, mul_zero]
    rw [h1, h2, h]
  obtain ⟨E, hE, hcard⟩ :
      ∃ E : Finset (Word 6), (∀ w, w ∈ E ↔ (∑ i, w i) = 0) ∧ E.card = 32 :=
    ⟨Finset.filter (fun w : Word 6 => ∑ i, w i = 0) Finset.univ, fun w => by simp, even_card⟩
  -- Each row adds its weight to one word with sum zero.
  have hinner : ∀ j, (∑ w ∈ E, if G.x (S j) = w then μ j else 0) = μ j := by
    intro j
    refine (Finset.sum_eq_single_of_mem (G.x (S j)) ?_ ?_).trans
      (if_pos (rfl : G.x (S j) = G.x (S j)))
    · exact (hE _).2 (G.x_even (S j))
    · intro w _ hne
      exact if_neg fun h => hne h.symm
  have hsumE : (∑ w ∈ E, ∑ j, if G.x (S j) = w then μ j else 0) = 1 := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun j _ => hinner j).trans hμ
  have hconstE : (∑ w ∈ E, ∑ j, if G.x (S j) = w then μ j else 0) =
      ∑ _w ∈ E, ∑ j, if G.x (S j) = z then μ j else 0 :=
    Finset.sum_congr rfl fun w hw => (hconst w ((hE w).1 hw)).trans (hconst z hz).symm
  have h3 := hsumE
  rw [hconstE, Finset.sum_const, nsmul_eq_mul, hcard] at h3
  have h4 : (32 : ℝ) * (∑ j, if G.x (S j) = z then μ j else 0) = 1 := by
    exact_mod_cast h3
  linarith

#print axioms x_even
#print axioms mass_eq

end RailBridge.Trail.Ports

/-!
# Words with letters at three positions

Scope: a word of length 6 that is zero apart from the positions `t 0`, `t 1`, `t 2`.

* `place_restrict`: the word is `place t` of its three letters.
* `even_restrict`: if the word has sum zero, its three letters have sum zero.
-/

namespace RailBridge.Trail

/-- A word that is zero apart from the positions of `t` is `place t` of its letters there. -/
theorem place_restrict (t : Fin 3 ↪ Fin 6) (u : Word 6)
    (hu : ∀ j, j ∉ Finset.univ.map t → u j = 0) : u = place t (fun i => u (t i)) := by
  funext j
  simp only [place, Finset.sum_apply]
  by_cases hj : j ∈ Finset.univ.map t
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    rw [Finset.sum_eq_single i, Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_apply, if_neg]
      exact fun h => hb (t.injective h).symm
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [hu j hj]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.single_apply, if_neg]
    rintro rfl
    exact hj (Finset.mem_map_of_mem t (Finset.mem_univ i))

/-- If a word with sum zero is zero apart from the positions of `t`, its letters at these
positions have sum zero. -/
theorem even_restrict (t : Fin 3 ↪ Fin 6) (u : Word 6)
    (hu : ∀ j, j ∉ Finset.univ.map t → u j = 0) (h : ∑ j, u j = 0) :
    (∑ i, u (t i)) = 0 :=
  (sum_place t fun i => u (t i)).symm.trans (by rw [← place_restrict t u hu]; exact h)

#print axioms place_restrict
#print axioms even_restrict

end RailBridge.Trail
