import LegCharge
import TriangleLeg
import TreeMetric

/-!
# Triangle charges

The three tree legs and the three half arm errors satisfy the modular charge bound.
-/

namespace HalfCuts

open Finset

/-- The tree leg from the first vertex to the median of a triple. -/
def legLen {V : Type} [DecidableEq V] (L : Multiset (Finset V)) (i j l : V) : ℕ :=
  (lengthSum L i j + lengthSum L i l - lengthSum L j l) / 2

private theorem error_even {V : Type} {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (D : V → V → ℕ) (he : ∀ i j, Even (D i j + q i + q j)) (i j : V) :
    Even (armError k q D i j) := by
  obtain ⟨t, ht⟩ := he i j
  have htotal := arm_total hk q D i j ⟨t, ht⟩
  ring_nf at htotal ⊢
  have hle : t ≤ k * armPrice k q D i j := by omega
  refine ⟨k * armPrice k q D i j - t, ?_⟩
  omega

private theorem legLen_spec {V : Type} [DecidableEq V] (q : V → ℕ)
    (L : Multiset (Finset V)) (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (i j l : V) :
    2 * legLen L i j l + lengthSum L j l = lengthSum L i j + lengthSum L i l := by
  have htri := lengthSum_triangle L j i l
  rw [length_symm L j i] at htri
  obtain ⟨p, hp⟩ := he i j
  obtain ⟨r, hr⟩ := he i l
  obtain ⟨s, hs⟩ := he j l
  have hle : s + q i ≤ p + r := by omega
  have hnum : lengthSum L i j + lengthSum L i l - lengthSum L j l =
      2 * (p + r - s - q i) := by omega
  unfold legLen
  rw [hnum]
  omega

/-- Triangle legs and half arm errors pay all three endpoint charges. -/
theorem triangle_charge {V : Type} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) (i j l : V) :
    ((legCharge k (legLen L i j l) (q i) +
      legCharge k (legLen L j i l) (q j) +
      legCharge k (legLen L l i j) (q l) : ℕ) : ℝ) ≤
      ((lengthSum L i j : ℝ) + lengthSum L i l + lengthSum L j l) / 2 +
        ((k : ℝ) + 1) * triError k q (lengthSum L) i j l := by
  let D := lengthSum L
  let a := legLen L i j l
  let b := legLen L j i l
  let c := legLen L l i j
  obtain ⟨u, hu⟩ := error_even (by omega : 0 < k) q D he i j
  obtain ⟨v, hv⟩ := error_even (by omega : 0 < k) q D he i l
  obtain ⟨w, hw⟩ := error_even (by omega : 0 < k) q D he j l
  have hleg₁ : 2 * a + D j l = D i j + D i l := legLen_spec q L he i j l
  have hleg₂ : 2 * b + D i l = D i j + D j l := by
    simpa [b, D, length_symm L j i] using legLen_spec q L he j i l
  have hleg₃ : 2 * c + D i j = D i l + D j l := by
    simpa [c, D, length_symm L l i, length_symm L l j] using legLen_spec q L he l i j
  have hab := arm_total (by omega : 0 < k) q D i j (he i j)
  have hac := arm_total (by omega : 0 < k) q D i l (he i l)
  have hbc := arm_total (by omega : 0 < k) q D j l (he j l)
  rw [hu] at hab
  rw [hv] at hac
  rw [hw] at hbc
  ring_nf at hab hac hbc
  have hmod₁ : (a + q i + u + v) % k = w % k := by
    have heq : a + q i + u + v + k * armPrice k q D j l =
        w + k * (armPrice k q D i j + armPrice k q D i l) := by
      rw [Nat.mul_add]
      omega
    have hm := congrArg (fun n : ℕ => n % k) heq
    simpa [Nat.add_mod, Nat.mul_mod] using hm
  have hmod₂ : (b + q j + u + w) % k = v % k := by
    have heq : b + q j + u + w + k * armPrice k q D i l =
        v + k * (armPrice k q D i j + armPrice k q D j l) := by
      rw [Nat.mul_add]
      omega
    have hm := congrArg (fun n : ℕ => n % k) heq
    simpa [Nat.add_mod, Nat.mul_mod] using hm
  have hmod₃ : (c + q l + v + w) % k = u % k := by
    have heq : c + q l + v + w + k * armPrice k q D i j =
        u + k * (armPrice k q D i l + armPrice k q D j l) := by
      rw [Nat.mul_add]
      omega
    have hm := congrArg (fun n : ℕ => n % k) heq
    simpa [Nat.add_mod, Nat.mul_mod] using hm
  have hcharge := leg_charge k a b c (q i) (q j) (q l) u v w hk hmod₁ hmod₂ hmod₃
  have hperim : D i j + D i l + D j l = 2 * (a + b + c) := by omega
  have herror : triError k q D i j l = (u + v + w : ℕ) := by
    unfold triError
    rw [hu, hv, hw]
    push_cast
    ring
  have hcast : ((legCharge k a (q i) + legCharge k b (q j) +
      legCharge k c (q l) : ℕ) : ℝ) ≤
      ((a + b + c + (k + 1) * (u + v + w) : ℕ) : ℝ) := by exact_mod_cast hcharge
  change ((legCharge k a (q i) + legCharge k b (q j) +
      legCharge k c (q l) : ℕ) : ℝ) ≤
      ((D i j : ℝ) + D i l + D j l) / 2 +
        ((k : ℝ) + 1) * triError k q D i j l
  rw [herror]
  push_cast at hcast ⊢
  have hpcast : ((lengthSum L i j : ℝ) + lengthSum L i l + lengthSum L j l) =
      2 * ((a + b + c : ℕ) : ℝ) := by exact_mod_cast hperim
  change ((D i j : ℝ) + D i l + D j l) = _ at hpcast
  push_cast at hpcast
  rw [hpcast]
  linarith

#print axioms triangle_charge

end HalfCuts
