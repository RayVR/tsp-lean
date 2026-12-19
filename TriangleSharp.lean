import TriangleHamiltonian
import StrictTriangles
import WalkPeriods

/-!
# The sharp metric factor for uniform triangle expansions

At each positive length, equality in the lower bound is equivalent
to a uniform cover by perfect matchings with connected complements.
The condition on the cubic graph is independent of the length.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}
  {f : City I n → City I n → ℕ}

/-- Use one copy of each matching for each position on the augmented path.
Each matched rail can change in each copy. -/
theorem HamiltonianCover.packing (hn : 0 < n)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    {k : ℕ} (h : HamiltonianCover R k) :
    WalkPacking x (3 * k * (n + 2)) ↑(k * (4 * n + 6)) := by
  obtain ⟨D,hD,hcount,hconn⟩ := h
  have hlength : ∀ i : I, 2 ≤ (rails n i).length := by
    intro i
    rw [rails_length]
    omega
  have hs (j) : HasSchedule R (fun i => (rails n i).length - 1)
      (D j) (n + 2) 1 := by
    apply full_schedule _ (hconn j)
    intro i
    rw [rails_length]
    omega
  have hp := strict_packing_of_cover (rails_cover n) hlength hx hv hR htri
    D hD hcount (by omega : 1 ≤ n + 2) hs
  have he : 2 * (((2 * k * (n + 2) - k * 1) : ℕ) : ℝ) = ↑(k * (4 * n + 6)) := by
    rw [Nat.cast_sub (show k * 1 ≤ 2 * k * (n + 2) by nlinarith)]
    push_cast
    ring
  rwa [he] at hp

/-- The tour list attains the sharp factor on one metric.
The list gives the same upper bound for all metrics. -/
theorem uniform_triangle_factor (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (hv : Value r R x) (hx : SubtourFeasible x) :
    ∃ p q : ℕ, 0 < q ∧
      (4 * (n : ℝ) + 6) / (3 * (n + 2)) ≤ (p : ℝ) / q ∧
      ((p : ℝ) / q = (4 * (n : ℝ) + 6) / (3 * (n + 2)) ↔
        ∃ k : ℕ, 0 < k ∧ HamiltonianCover R k) ∧
      ∃ (c : City I n → City I n → ℝ) (l : Fin q → List (City I n)),
        (∀ i j, c i j = c j i) ∧ (∀ i, c i i = 0) ∧
        (∀ i j k, c i k ≤ c i j + c j k) ∧ objective c x = 1 ∧
        (∀ L, IsTour r L → (p : ℝ) / q ≤ pathCost c r L r) ∧
        (∀ j, IsTour r (l j) ∧ pathCost c r (l j) r = (p : ℝ) / q) ∧
        ∀ C : City I n → City I n → ℝ, (∀ i j, C i j = C j i) →
          (∀ i, C i i = 0) → (∀ i j k, C i k ≤ C i j + C j k) →
          (∑ j, pathCost C r (l j) r) ≤ p * objective C x := by
  have hlength : ∀ i : I, 2 ≤ (rails n i).length := by
    intro i
    rw [rails_length]
    omega
  have hodd (p) : ∃ m, Odd m ∧ (R ^ m) p = p :=
    ⟨3,by decide,by simpa [pow_succ,Equiv.Perm.mul_apply] using htri p⟩
  have hi := port_injective r (rails n) (rails_nodup n)
    (fun _ _ => rails_disjoint n) hlength
  have hhalf := (cap_extreme r (rails n) R hsize hi hodd hx hv).2
  have hden (u v) : ∃ a : ℕ, ((2 : ℕ) : ℝ) * x u v = a := by
    rcases hhalf u v with h | h | h
    · exact ⟨0,by norm_num [h]⟩
    · exact ⟨1,by norm_num [h]⟩
    · exact ⟨2,by norm_num [h]⟩
  obtain ⟨q,p,hq,hp,hm,_,htours⟩ := sharp_walk_period hsize r hx (by decide : 0 < 2) hden
  have hc := cover_of_sharp_packing hn hsize hR (no_two_cycle hR htri) htri
    hv hx (Nat.cast_nonneg p) (m := q)
  have hq' : 0 < (q : ℝ) := by positivity
  have hpos : 0 < 3 * ((n : ℝ) + 2) := by positivity
  have hlow : (4 * (n : ℝ) + 6) / (3 * (n + 2)) ≤ (p : ℝ) / q := by
    rw [div_le_div_iff₀ hpos hq']
    by_contra! hlt
    have he := (hc (by linarith) hp).1
    linarith
  refine ⟨p,q,hq,hlow,?_,htours⟩
  constructor
  · intro he
    rw [div_eq_div_iff hq'.ne' hpos.ne'] at he
    obtain ⟨k,hk,_,hD⟩ := (hc (by linarith) hp).2
    exact ⟨k,by omega,hD⟩
  rintro ⟨k,hk,hD⟩
  apply le_antisymm _ hlow
  rw [div_le_div_iff₀ hq' hpos]
  have h := hm (hD.packing hn hR htri hv hx)
  have hreal : (p : ℝ) * (3 * (k : ℝ) * (n + 2)) ≤ q * (k * (4 * (n : ℝ) + 6)) := by
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ))
  linarith

#print axioms HamiltonianCover.packing
#print axioms uniform_triangle_factor

end

end RailBridge.Subdivision
