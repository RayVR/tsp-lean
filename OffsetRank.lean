import CircuitTests

/-!
# Dimension bound on a support

Each label vector in `P` has zero weighted sum on `S`.
Thus a vector with constant label on `S` belongs to the radical `Q`.
A linear map from `P` to `S` without two points gives the dimension bound.
-/

namespace RailBridge.Chords
open Module Finset
variable {K V W : Type} [Field K] [Fintype V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [AddCommGroup W] [Module K W] [FiniteDimensional K W] in
private lemma eq_zero_of_card_le_one {w : V → K} {S : Finset V}
    (hw : ∀ v, v ∈ S ↔ w v ≠ 0) (hz : ∑ v, w v = 0) (hcard : S.card ≤ 1) :
    ∀ v, w v = 0 := by
  intro v
  by_contra hv
  have hvS : v ∈ S := (hw v).mpr hv
  have hsingle : ∑ u, w u = w v := by
    refine sum_eq_single v (fun u _ huv => ?_) (fun h => absurd (mem_univ v) h)
    by_contra hu
    have hlt : 1 < S.card := one_lt_card.mpr ⟨u, (hw u).mpr hu, v, hvS, huv⟩
    omega
  exact hv (hsingle.symm.trans hz)

omit [AddCommGroup W] [Module K W] [FiniteDimensional K W] in
private lemma eq_at_pivot {w f : V → K} {S : Finset V} {v u : V}
    (hw : ∀ t, t ∈ S ↔ w t ≠ 0) (hz : ∑ t, w t = 0) (hf : ∑ t, w t * f t = 0)
    (hu : u ∈ S) (ht : ∀ t ∈ S, t ≠ u → f t = f v) :
    f u = f v := by
  have hzero : ∑ t, w t * (f t - f v) = 0 := by
    simp only [mul_sub, sum_sub_distrib, hf, ← sum_mul, hz, zero_mul, sub_self]
  have hsingle : ∑ t, w t * (f t - f v) = w u * (f u - f v) := by
    refine sum_eq_single u (fun t _ htu => ?_) (fun h => absurd (mem_univ u) h)
    by_cases hwt : w t = 0
    · rw [hwt, zero_mul]
    · rw [ht t ((hw t).mpr hwt) htu, sub_self, mul_zero]
  have hwu : w u ≠ 0 := (hw u).mp hu
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hsingle.symm.trans hzero)).resolve_left hwu)

omit [FiniteDimensional K W] in
private lemma mem_Q_of_const {P Q : Submodule K W} {F : W →ₗ[K] (V → K)} {w : V → K}
    {S : Finset V} {x : W} {c : K}
    (hw : ∀ v, v ∈ S ↔ w v ≠ 0) (hh : ∀ y ∈ P, ∑ v, w v * F y v = 0)
    (hr : ∀ z, z ∈ Q ↔ z ∈ P ∧ ∀ y ∈ P, (∑ v, w v * F z v * F y v) = 0)
    (hx : x ∈ P) (hc : ∀ t ∈ S, F x t = c) :
    x ∈ Q := by
  refine (hr x).mpr ⟨hx, fun y hy => ?_⟩
  have hterm : ∀ t : V, w t * F x t * F y t = c * (w t * F y t) := by
    intro t
    by_cases hwt : w t = 0
    · simp [hwt]
    · rw [hc t ((hw t).mpr hwt)]
      ring
  simp only [hterm, ← mul_sum, hh y hy, mul_zero]

theorem zone_rank (P Q : Submodule K W) (F : W →ₗ[K] (V → K)) (w : V → K)
    (S : Finset V) (hw : ∀ v, v ∈ S ↔ w v ≠ 0)
    (hz : ∑ v, w v = 0) (hh : ∀ x ∈ P, ∑ v, w v * F x v = 0)
    (hr : ∀ x, x ∈ Q ↔ x ∈ P ∧ ∀ y ∈ P, (∑ v, w v * F x v * F y v) = 0) :
    finrank K P ≤ finrank K Q + (S.card - 2) := by
  classical
  by_cases hcard : S.card ≤ 1
  · have hw0 : ∀ v, w v = 0 := eq_zero_of_card_le_one hw hz hcard
    have hPQ : P ≤ Q := fun x hx => (hr x).mpr ⟨hx, fun y _ => by simp [hw0]⟩
    exact (Submodule.finrank_mono hPQ).trans (Nat.le_add_right _ _)
  · obtain ⟨v, hvS, u, huS, hvu⟩ := one_lt_card.mp (Nat.lt_of_not_ge hcard)
    let T : Finset V := (S.erase v).erase u
    let L : P →ₗ[K] (T → K) :=
      { toFun := fun x t => F x.1 t.1 - F x.1 v
        map_add' := fun x y => by ext t; simp; ring
        map_smul' := fun c x => by ext t; simp [mul_sub] }
    have hker : ∀ x ∈ LinearMap.ker L, x.1 ∈ Q := by
      intro x hx
      have hT : ∀ t ∈ S, t ≠ u → F x.1 t = F x.1 v := by
        intro t htS htu
        by_cases htv : t = v
        · rw [htv]
        · have htT : t ∈ T := mem_erase.mpr ⟨htu, mem_erase.mpr ⟨htv, htS⟩⟩
          exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hx) ⟨t, htT⟩)
      have hu_eq : F x.1 u = F x.1 v := eq_at_pivot hw hz (hh x.1 x.2) huS hT
      refine mem_Q_of_const (c := F x.1 v) hw hh hr x.2 fun t htS => ?_
      by_cases htu : t = u
      · rw [htu, hu_eq]
      · exact hT t htS htu
    let ι : LinearMap.ker L →ₗ[K] Q :=
      { toFun := fun x => ⟨x.1.1, hker x.1 x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ι := fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Q => (z : W)) hab))
    have hker_le : finrank K (LinearMap.ker L) ≤ finrank K Q :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have hTcard : T.card = S.card - 2 := by
      have hu' : u ∈ S.erase v := mem_erase.mpr ⟨hvu.symm, huS⟩
      rw [card_erase_of_mem hu', card_erase_of_mem hvS, Nat.sub_sub]
    have hrange_le : finrank K (LinearMap.range L) ≤ S.card - 2 := by
      calc
        finrank K (LinearMap.range L) ≤ finrank K (T → K) := Submodule.finrank_le _
        _ = Fintype.card T := Module.finrank_fintype_fun_eq_card K
        _ = T.card := Fintype.card_coe T
        _ = S.card - 2 := hTcard
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    omega

#print axioms zone_rank

end RailBridge.Chords

/-!
# The number of marks across an offset direction

Only vertices with different shifts at the two visits contribute to the sum.
-/

namespace RailBridge.Chords
open Finset Module
variable {V I K : Type} [Fintype V] [Field K] [CharP K 2]
    {R : Equiv.Perm (V × Bool)} {tag : V × Bool → I}
    {p : V × Bool → K} {s : V → K} {a : I → K}

def jump (tag : V × Bool → I) (s : V → K) (z : I → K) (v : V) :=
  (z (tag (v,false)) + z (tag (v,true))) * s v

omit [CharP K 2] in
theorem portForm_jump (z : I → K) (x y : VisitPair V K) :
    portForm tag s z x y = ∑ v, jump tag s z v * x.1 v * y.1 v := by
  simp only [portForm, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    Fintype.sum_bool, jump, add_mul, add_comm]

omit [CharP K 2] in
theorem jump_zero (ht : ∀ e, tag (R e) = tag e) (z : I → K)
    {x : VisitPair V K} (hx : x ∈ primitives R s) :
    ∑ v, jump tag s z v * x.1 v = 0 := by
  have hz := port_sum_change hx (d := fun e => z (tag e)) (fun e => congrArg z (ht e))
  rw [Fintype.sum_prod_type] at hz
  simpa only [Fintype.sum_bool, jump, add_mul, mul_assoc, add_comm] using hz

omit [CharP K 2] in
theorem portForm_rank (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    {P Q : Submodule K (VisitPair V K)} (hle : P ≤ primitives R s)
    (z : I → K) (S : Finset V) (hs : ∀ v, v ∈ S ↔ jump tag s z v ≠ 0)
    (hr : ∀ x, x ∈ Q ↔ x ∈ P ∧ ∀ y ∈ P, portForm tag s z x y = 0) :
    finrank K P ≤ finrank K Q + (S.card - 2) := by
  let u : VisitPair V K := (fun _ => 1, p)
  have hu : u ∈ primitives R s := fun e => by simp only [u, hp, mul_one]
  refine zone_rank P Q (LinearMap.fst K _ _) _ S hs ?_ ?_ ?_
  · simpa only [u, mul_one] using jump_zero ht z hu
  · exact fun x hx => jump_zero ht z (hle hx)
  · intro x
    simp only [hr, portForm_jump, LinearMap.fst_apply]

theorem portForm_alt (ht : ∀ e, tag (R e) = tag e) (z : I → K)
    (r : K) (hw : ∀ v, jump tag s z v = 0 ∨ jump tag s z v = r)
    {x : VisitPair V K} (hx : x ∈ primitives R s) :
    portForm tag s z x x = 0 := by
  rw [portForm_jump]
  by_cases hr : r = 0
  · subst r
    exact sum_eq_zero fun v _ => by rw [(or_self_iff.mp (hw v)), zero_mul, zero_mul]
  refine (mul_eq_zero.mp (show r * (∑ v, jump tag s z v * x.1 v * x.1 v) = 0 from ?_)).resolve_left hr
  calc
    _ = ∑ v, (jump tag s z v * x.1 v) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rcases hw v with h|h <;> rw [h] <;> ring
    _ = (∑ v, jump tag s z v * x.1 v) ^ 2 := by
      simpa only [frobenius_def] using
        (map_sum (frobenius K 2) (fun v => jump tag s z v * x.1 v) univ).symm
    _ = 0 := by rw [jump_zero ht z hx]; simp

#print axioms portForm_rank
#print axioms portForm_alt

end RailBridge.Chords
