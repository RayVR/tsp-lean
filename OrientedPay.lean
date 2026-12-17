import OrientedCuts

namespace FractionalCuts

open Finset

private theorem payment_atCenter {V : Type} [Fintype V] [DecidableEq V]
    (T : V → V → V → ℝ) (S : Finset V) :
    payment T (atCenter S) = oneLoss T S := by
  classical
  unfold payment atCenter oneLoss
  simp only [ite_mul, one_mul, zero_mul]
  have hS : S = Finset.univ.filter (fun v => v ∈ S) := by ext; simp
  have hC : Sᶜ = Finset.univ.filter (fun v => v ∉ S) := by ext; simp
  calc
    _ = ∑ v ∈ Finset.univ.filter (fun v => v ∈ S),
        ∑ a ∈ Finset.univ.filter (fun a => a ∉ S),
          ∑ b ∈ Finset.univ.filter (fun b => b ∉ S), T v a b := by
      simp_rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ S
      · simp only [hv, true_and, if_pos]
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a ∈ S <;> simp [ha]
      · simp [hv]
    _ = _ := by rw [← hS, ← hC]

private theorem payment_const_mul {V : Type} [Fintype V]
    (T p : V → V → V → ℝ) (c : ℝ) :
    payment T (fun v a b => c * p v a b) = c * payment T p := by
  unfold payment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem payment_signTurn {V : Type} [Fintype V] [DecidableEq V]
    (T : V → V → V → ℝ) (S : Finset V) :
    payment T (signTurn S) = loss T S - 2 * oneLoss T S := by
  unfold signTurn
  have hfun : (fun v a b => turn S v a b - 2 * atCenter S v a b) =
      fun v a b => turn S v a b + (-2) * atCenter S v a b := by
    funext v a b
    ring
  rw [hfun, payment_add, payment_const_mul, payment_atCenter]
  have hturn : payment T (turn S) = loss T S := rfl
  rw [hturn]
  ring

private theorem payment_joined {V : Type} [Fintype V]
    (T : V → V → V → ℝ) (R : V → V → ℝ) :
    payment T (fun _ a b => R a b) = 2 * objective R (joined T) := by
  unfold payment objective joined
  ring_nf
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]

theorem OrientedBound.signed_payment {V J : Type} [Fintype V]
    [DecidableEq V] [Fintype J] {S : J → Finset V} {w : J → ℝ}
    {R d x : V → V → ℝ} {T : V → V → V → ℝ}
    (h : OrientedBound S w R d) (ht : FullTurns x T) :
    (∑ j, w j * (loss T (S j) - 2 * oneLoss T (S j))) ≤
      4 * objective R x + 2 * objective R (joined T) := by
  classical
  let p : V → V → V → ℝ := fun v a b =>
    ∑ j, w j * signTurn (S j) v a b
  let q : V → V → V → ℝ := fun v a b =>
    (R v a + R v b) + R a b
  have hpq : ∀ v a b, a ≠ b → p v a b ≤ q v a b := by
    intro v a b hab
    exact h.perimeter v a b hab
  have hmono : payment T p ≤ payment T q := ht.pay_mono hpq
  have hp : payment T p =
      ∑ j, w j * (loss T (S j) - 2 * oneLoss T (S j)) := by
    rw [show payment T p =
        payment T (fun v a b => ∑ j ∈ Finset.univ,
          w j * signTurn (S j) v a b) by rfl]
    rw [payment_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [payment_const_mul, payment_signTurn]
  have hq : payment T q =
      4 * objective R x + 2 * objective R (joined T) := by
    rw [show payment T q = payment T
        (fun v a b => (R v a + R v b) + R a b) by rfl]
    rw [payment_add, ht.arms, payment_joined]
  rw [hp, hq] at hmono
  exact hmono

#print axioms OrientedBound.signed_payment

end FractionalCuts
