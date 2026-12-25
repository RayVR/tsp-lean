import OddCapEdges
import RailSplitNecessary

/-!
# Path quotas after each shortcut returns to its two arms

A shortcut adds one traversal of each arm. It changes a cut by zero or two.
The cap count at a port is the sum of the direct and shortcut counts there.
-/

namespace RailBridge.Subdivision.Triangles

open Finset FractionalCuts LineCore

variable {I : Type} [Fintype I] {n k : ℕ} {R : Equiv.Perm (I × Bool)}

private theorem arm_sum (R : Equiv.Perm (I × Bool)) (y : City I (n+2) → ℕ)
    (c : City I (n+2) → City I (n+2) → ℕ) (hs : ∀ u v, c u v = c v u) :
    (∑ v, y v * (c v (rise R v) + c v (fall R v))) =
      (∑ i, ∑ t : Fin (n+2), (y (i,t.castSucc) + y (i,t.succ)) * c (i,t.castSucc) (i,t.succ)) +
      ∑ p, y (tip _ p) * c (tip _ p) (tip _ (R p)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun p =>
    y (tip _ p) * c (tip _ p) (tip _ (R p))),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_add,sum_add_distrib]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ
    (fun t => y (i,t) * c (i,t) (fall R (i,t))),Fintype.sum_bool]
  have hrev (t : Fin (n+2)) : c (i,t.succ) (i,t.castSucc) = c (i,t.castSucc) (i,t.succ) := hs _ _
  simp only [rise,fall,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.cases_zero,
    Fin.cases_succ,hrev,tip,if_true,Bool.false_eq_true,if_false,add_mul,sum_add_distrib]
  ac_rfl

private theorem cut_return (R : Equiv.Perm (I × Bool))
    (s : I → Fin (n+2) → ℕ) (y : City I (n+2) → ℕ) (x : I × Bool → ℕ)
    (g : City I (n+2) → Bool)
    (h : 2 ≤ rowPrice R s y x (cutPrice g) ∧ Even (rowPrice R s y x (cutPrice g))) :
    let z := (∑ i, ∑ t : Fin (n+2), if g (i,t.castSucc) ≠ g (i,t.succ)
      then s i t + (y (i,t.castSucc) + y (i,t.succ)) else 0) +
      ∑ p, if g (tip _ p) ≠ g (tip _ (R p)) then x p + y (tip _ p) else 0
    2 ≤ z ∧ Even z := by
  intro z
  let d (v : City I (n+2)) := if g v ≠ g (rise R v) ∧ g v ≠ g (fall R v) then y v else 0
  have hstep (v) : y v * (cutPrice g v (rise R v) + cutPrice g v (fall R v)) =
      y v * cutPrice g (rise R v) (fall R v) + 2 * d v := by
    cases ha : g v <;> cases hb : g (rise R v) <;> cases hc : g (fall R v) <;>
      simp [cutPrice,d,ha,hb,hc,mul_comm]
  have ht := arm_sum R y (cutPrice g) (fun _ _ => if_congr ne_comm rfl rfl)
  simp_rw [hstep] at ht
  have hmul (u v : City I (n+2)) (t : ℕ) :
      (if g u ≠ g v then t else 0) = t * cutPrice g u v := by simp [cutPrice]
  have heq : z = rowPrice R s y x (cutPrice g) + 2 * ∑ v, d v := by
    simp only [z,hmul,add_mul,sum_add_distrib,rowPrice] at ht ⊢
    rw [← mul_sum] at ht
    omega
  rw [heq,Nat.even_add]
  exact ⟨by omega,iff_of_true h.2 (even_two_mul _)⟩

omit [Fintype I] in
private theorem mod_two_sum (S : Finset (I × Bool)) (b : I × Bool → ℕ) :
    Even (∑ p ∈ S, b p % 2) ↔ Even (∑ p ∈ S, b p) := by
  rw [Nat.even_iff,Nat.even_iff,Finset.sum_nat_mod S 2 b]

variable [DecidableEq I]

/-- Each row gives a connected set of edges with no repetitions.
The odd quota can decrease by two for each complete set of omissions. -/
theorem odd_projection (hR : ∀ p, p.1 ≠ (R p).1) {r : City I (n+2)}
    {U : City I (n+2) → City I (n+2) → City I (n+2) → ℝ}
    {m : City I (n+2) → City I (n+2) → City I (n+2) → ℕ}
    (hu : TripleWeights U) (hi : ∀ i j l, 3 * U i j l = m i j l)
    (ho : ∀ c, (∀ i j, c i j = c j i) →
      3 * objective c (used U) = (∑ i, (2 * steps c i + skips c i)) +
        ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p))))
    (hp : Packed r k (fun i j l => k * m i j l)) :
    ∃ b : Fin (3*k) → I × Bool → ℕ,
      (∀ j i, Even (∑ p ∈ incident R i, b j p)) ∧
      (∀ j, Connected (fun p : I × Bool => (p.1,(R p).1))
        (univ.filter fun p => 0 < b j p)) ∧
      (∀ j p, b j p ≤ 1) ∧ (∀ p, (∑ j, b j p) ≤ 2*k) ∧ (∀ p, Even (∑ j, b j p)) ∧
      ∀ i, ∃ t, (n+2)*t ≤ k ∧
        (∑ j, if Odd (∑ p ∈ side R (i,false), b j p) then 1 else 2) ≤ 4*k+2*t := by
  obtain ⟨s,y,x,hs,hy,hx,hd,hc⟩ := packing_loads hR hu hi ho hp
  let w := fun j i (t : Fin (n+2)) => s j i t + (y j (i,t.castSucc) + y j (i,t.succ))
  let b := fun j p => x j p + y j (tip _ p)
  have hw (i t) : ∑ j, w j i t ≤ 4*k := by
    simp only [w,sum_add_distrib]
    have := hs i t
    have := hy (i,t.castSucc)
    have := hy (i,t.succ)
    omega
  have hb (p) : ∑ j, b j p = 2*k := by
    simp only [b,sum_add_distrib]
    have := hx p
    have := hy (tip _ p)
    omega
  obtain ⟨a,ha,he,hcon⟩ := port_counts_of_steps (L := fun _ => n+2)
    (fun _ => Nat.succ_le_succ (Nat.zero_le _)) hR w b hw (by
      intro j g hg
      let z := fun v : City I (n+2) => g ⟨v.1,v.2⟩
      have hz : PathSubtour.Nonconstant z := by
        obtain ⟨u,v,h⟩ := hg
        exact ⟨(u.1,u.2),(v.1,v.2),h⟩
      exact cut_return R (s j) (y j) (x j) z (hc j z hz))
  obtain ⟨he',_,hq⟩ := port_parity_bound hR ha (fun p => (hb p).le) he hcon
  refine ⟨fun j p => b j p % 2,?_,?_,?_,?_,?_,?_⟩
  · exact fun j i => (mod_two_sum _ (b j)).mpr (he' j i)
  · exact fun j => odd_caps_connected (hd j) (fun g hg => (hc j g hg).1)
  · exact fun j p => Nat.le_of_lt_succ (Nat.mod_lt (b j p) (by decide : 0 < 2))
  · exact fun p => (sum_le_sum fun j _ => Nat.mod_le (b j p) 2).trans (hb p).le
  · intro p
    rw [Nat.even_iff,← Finset.sum_nat_mod univ 2 (fun j => b j p),hb]
    omega
  simpa only [← Nat.not_even_iff_odd,mod_two_sum] using hq

#print axioms odd_projection

end RailBridge.Subdivision.Triangles
