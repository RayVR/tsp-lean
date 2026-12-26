import Mathlib.GroupTheory.Perm.Fin

/-!
# Cyclic orders in finite clusters

Each nontrivial fiber admits one cyclic order. The union of these orders
preserves each fiber and connects all elements of each fiber.
-/

namespace RailBridge

open Equiv

/-- A binary color that agrees along a cyclic order is constant. -/
theorem fin_rotate_constant {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Bool)
    (hf : ∀ i, f i = f (finRotate n i)) : ∀ i j, f i = f j := by
  have hmove (i : Fin n) : finRotate n i ≠ i := by
    rw [← Equiv.Perm.mem_support]
    rw [support_finRotate_of_le hn]
    exact Finset.mem_univ i
  have hpow (m : ℕ) (i : Fin n) : f i = f (((finRotate n) ^ m) i) := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (hf _)
  intro i j
  have hs := (isCycle_finRotate_of_le hn).sameCycle (hmove i) (hmove j)
  obtain ⟨m, hm⟩ := hs.exists_nat_pow_eq
  exact (hpow m i).trans (congrArg f hm)

/-- A finite partition with no singleton fiber has a cyclic order on each fiber. -/
theorem cluster_order {X V : Type*} [Fintype X] [DecidableEq X]
    (color : X → V) (h : ∀ i, ∃ j, color i = color j ∧ i ≠ j) :
    ∃ R : Equiv.Perm X, (∀ i, R i ≠ i) ∧ (∀ i, color (R i) = color i) ∧
      ∀ f : X → Bool, (∀ i, f i = f (R i)) →
        ∀ i j, color i = color j → f i = f j := by
  classical
  let Y := Set.range color
  let color' : X → Y := fun i ↦ ⟨color i, ⟨i, rfl⟩⟩
  let F := fun v : Y ↦ {i : X // color' i = v}
  let pack : X ≃ Σ v, F v := (Equiv.sigmaFiberEquiv color').symm
  have hcard (v : Y) : 2 ≤ Fintype.card (F v) := by
    obtain ⟨i, hi⟩ := v.2
    obtain ⟨j, hj, hij⟩ := h i
    have hjv : color j = v.1 := hj.symm.trans hi
    exact Fintype.one_lt_card_iff.mpr
      ⟨⟨i, Subtype.ext hi⟩, ⟨j, Subtype.ext hjv⟩,
        fun heq ↦ hij (congrArg Subtype.val heq)⟩
  let e : ∀ v, F v ≃ Fin (Fintype.card (F v)) := fun v ↦ Fintype.equivFin (F v)
  let P : ∀ v, Equiv.Perm (F v) := fun v ↦
    (e v).symm.permCongr (finRotate (Fintype.card (F v)))
  let S : Equiv.Perm (Σ v, F v) := Equiv.Perm.sigmaCongrRight P
  let R : Equiv.Perm X := pack.symm.permCongr S
  refine ⟨R, ?_, ?_, ?_⟩
  · intro i hRi
    let v : Y := ⟨color i, ⟨i, rfl⟩⟩
    let xi : F v := ⟨i, rfl⟩
    have hpack : pack i = ⟨v, xi⟩ := rfl
    have hp : S (pack i) = pack i := by
      apply pack.symm.injective
      simpa [R] using hRi
    rw [hpack] at hp
    simp [S, P] at hp
    have hne := hcard v
    have hm : finRotate (Fintype.card (F v)) (e v xi) ≠ e v xi := by
      rw [← Equiv.Perm.mem_support]
      rw [support_finRotate_of_le hne]
      exact Finset.mem_univ _
    exact hm (by simpa using congrArg (e v) hp)
  · intro i
    change color (((e ⟨color i, ⟨i, rfl⟩⟩).symm
      (finRotate (Fintype.card (F ⟨color i, ⟨i, rfl⟩⟩))
        (e ⟨color i, ⟨i, rfl⟩⟩ ⟨i, rfl⟩))).1) = color i
    exact congrArg Subtype.val ((e ⟨color i, ⟨i, rfl⟩⟩).symm _).2
  · intro f hf i j hij
    let v : Y := ⟨color i, ⟨i, rfl⟩⟩
    let fi : F v := ⟨i, rfl⟩
    let fj : F v := ⟨j, Subtype.ext hij.symm⟩
    let b : Fin (Fintype.card (F v)) → Bool := fun z ↦
      f (pack.symm ⟨v, (e v).symm z⟩)
    have hb (z : Fin (Fintype.card (F v))) :
        b z = b (finRotate (Fintype.card (F v)) z) := by
      let x := pack.symm ⟨v, (e v).symm z⟩
      have hx := hf x
      simpa [b, x, R, S, P] using hx
    have hc := fin_rotate_constant (hcard v) b hb (e v fi) (e v fj)
    simpa [b, fi, fj, v, pack] using hc

#print axioms fin_rotate_constant
#print axioms RailBridge.cluster_order

end RailBridge
