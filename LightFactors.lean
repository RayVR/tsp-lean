import FactorBlossomCut
import FactorMixture
import FactorParity

/-!
# Simple two-factors for light subtour points

A subtour-feasible matrix with all entries `≤ 2 / 3` gives a `Point` on the port
gadget.
Thus the matrix is in the convex hull of simple two-factors.
-/

namespace FactorGadget

open Finset FractionalCuts CutObjectives OddMatching

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem sum_defects {g : V → V → ℝ} (hg : ∀ a b, g a b = g b a)
    (S : Finset (V × Option V)) :
    (∑ a, ∑ b, g a b * delta S (port a b) (port b a)) =
      2 * ∑ e ∈ defects S, g e.1 e.2 := by
  let f := fun a b => if (a, b) ∈ defects S then g a b else 0
  have hterm (a b : V) :
      g a b * delta S (port a b) (port b a) = f a b + f b a := by
    by_cases hp : port a b ∈ S <;> by_cases hq : port b a ∈ S <;>
      simp only [port] at hp hq ⊢ <;>
      simp [f, defects, port, delta, hp, hq, hg]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hswap : (∑ a, ∑ b, f b a) = ∑ a, ∑ b, f a b := sum_comm
  rw [hswap, ← two_mul]
  congr 1
  rw [← Fintype.sum_prod_type (fun e : V × V => f e.1 e.2)]
  unfold f
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp

/-- Each odd-defect cut obeys the blossom bound when all entries are `≤ 2 / 3`. -/
theorem light_blossom {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hlight : ∀ a b, x a b ≤ 2 / 3)
    (S : Finset (V × Option V)) (ho : Odd (defects S).card) (A : Finset V) :
    2 ≤ ∑ a, ∑ b,
      ((1 - x a b) * delta S (port a b) (port b a) +
        x a b * |delta A a b - delta S (port a b) (port b a)|) := by
  have h1 (a b : V) : x a b ≤ 1 := by linarith [hlight a b]
  let term : V → V → ℝ := fun a b =>
    (1 - x a b) * delta S (port a b) (port b a) +
      x a b * |delta A a b - delta S (port a b) (port b a)|
  change 2 ≤ ∑ a, ∑ b, term a b
  have hterm_nonneg (a b : V) : 0 ≤ term a b :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr (h1 a b)) (delta_nonneg _ _ _))
      (mul_nonneg (hx.nonneg a b) (abs_nonneg _))
  by_cases h3 : 3 ≤ (defects S).card
  · have hcap_le :
        (∑ a, ∑ b, (1 - x a b) * delta S (port a b) (port b a)) ≤
          ∑ a, ∑ b, term a b :=
      sum_le_sum fun a _ => sum_le_sum fun b _ =>
        le_add_of_nonneg_right (mul_nonneg (hx.nonneg a b) (abs_nonneg _))
    have hcap :
        (∑ a, ∑ b, (1 - x a b) * delta S (port a b) (port b a)) =
          2 * ∑ e ∈ defects S, (1 - x e.1 e.2) :=
      sum_defects (g := fun a b => 1 - x a b) (fun a b => by simp [hx.symm a b]) S
    have hsum_ge : ((defects S).card : ℝ) * (1 / 3) ≤
        ∑ e ∈ defects S, (1 - x e.1 e.2) := by
      calc
        ((defects S).card : ℝ) * (1 / 3) = ∑ _ ∈ defects S, (1 / 3 : ℝ) := by
          simp
        _ ≤ ∑ e ∈ defects S, (1 - x e.1 e.2) :=
          sum_le_sum fun e _ => by linarith [hlight e.1 e.2]
    have hcard : (3 : ℝ) ≤ ((defects S).card : ℝ) := by exact_mod_cast h3
    linarith
  have hcard1 : (defects S).card = 1 := by
    rcases ho with ⟨k, hk⟩
    omega
  obtain ⟨⟨u, v⟩, hD⟩ := card_eq_one.mp hcard1
  have huv_mem : (u, v) ∈ defects S := by rw [hD]; simp
  have hpu : port u v ∈ S := (mem_filter.mp huv_mem).2.1
  have hpv : port v u ∉ S := (mem_filter.mp huv_mem).2.2
  have huv : u ≠ v := by
    intro h
    subst h
    exact hpv hpu
  by_cases hA : u ∈ A ↔ v ∈ A
  · have htu : term u v = 1 := by
      dsimp [term]
      have hdA : delta A u v = 0 := by
        by_cases hu : u ∈ A <;> simp [delta, hu, ← hA]
      have hdS : delta S (port u v) (port v u) = 1 := by simp [delta, hpu, hpv]
      rw [hdA, hdS]
      norm_num
    have htv : term v u = 1 := by
      dsimp [term]
      have hdA : delta A v u = 0 := by
        by_cases hu : u ∈ A <;> simp [delta, hu, ← hA]
      have hdS : delta S (port v u) (port u v) = 1 := by simp [delta, hpu, hpv]
      rw [hdA, hdS]
      norm_num
    have hne : ((u, v) : V × V) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
    calc
      (2 : ℝ) = term u v + term v u := by linarith
      _ = ∑ e ∈ ({(u, v), (v, u)} : Finset (V × V)), term e.1 e.2 := by
        rw [sum_pair hne]
      _ ≤ ∑ e : V × V, term e.1 e.2 :=
        sum_le_univ_sum_of_nonneg fun e => hterm_nonneg e.1 e.2
      _ = ∑ a, ∑ b, term a b := Fintype.sum_prod_type _
  have hAne : A.Nonempty := by
    by_cases hu : u ∈ A
    · exact ⟨u, hu⟩
    · by_cases hv : v ∈ A
      · exact ⟨v, hv⟩
      · exact (hA ⟨fun h => (hu h).elim, fun h => (hv h).elim⟩).elim
  have hAuniv : A ≠ univ := by
    intro h
    apply hA
    simp [h]
  have hcut : 2 ≤ cutWeight x A := hx.subtour A hAne hAuniv
  have hpoint (a b : V) :
      term a b = x a b * delta A a b +
        (1 - 2 * x a b) * delta S (port a b) (port b a) := by
    dsimp [term]
    by_cases hp : port a b ∈ S <;> by_cases hq : port b a ∈ S
    · have hdS : delta S (port a b) (port b a) = 0 := by simp [delta, hp, hq]
      rw [hdS]
      simp [abs_of_nonneg (delta_nonneg A a b)]
    · have hmem : (a, b) ∈ defects S := by
        simp [defects, port] at hp hq ⊢
        exact ⟨hp, hq⟩
      rw [hD, mem_singleton] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
      have hdA : delta A a b = 1 := by
        by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [delta, ha, hb] at hA ⊢
      have hdS : delta S (port a b) (port b a) = 1 := by simp [delta, hp, hq]
      rw [hdA, hdS]
      norm_num
      ring
    · have hmem : (b, a) ∈ defects S := by
        simp [defects, port] at hp hq ⊢
        exact ⟨hq, hp⟩
      rw [hD, mem_singleton] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
      have hdA : delta A a b = 1 := by
        by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [delta, ha, hb] at hA ⊢
      have hdS : delta S (port a b) (port b a) = 1 := by simp [delta, hp, hq]
      rw [hdA, hdS]
      norm_num
      ring
    · have hdS : delta S (port a b) (port b a) = 0 := by simp [delta, hp, hq]
      rw [hdS]
      simp [abs_of_nonneg (delta_nonneg A a b)]
  have hA_sum : (∑ a, ∑ b, x a b * delta A a b) = 2 * cutWeight x A := by
    have hobj := objective_delta hx.symm A
    unfold objective at hobj
    have hcomm : (∑ a, ∑ b, x a b * delta A a b) =
        ∑ a, ∑ b, delta A a b * x a b :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _
    linarith
  have hdef_sum :
      (∑ a, ∑ b, (1 - 2 * x a b) * delta S (port a b) (port b a)) =
        2 * (1 - 2 * x u v) := by
    rw [sum_defects (g := fun a b => 1 - 2 * x a b)
      (fun a b => by simp [hx.symm a b]) S, hD]
    simp
  have htotal : (∑ a, ∑ b, term a b) = 2 * cutWeight x A + 2 * (1 - 2 * x u v) := by
    simp_rw [hpoint, Finset.sum_add_distrib]
    rw [hA_sum, hdef_sum]
  linarith [h1 u v]

/-- A subtour-feasible matrix with all entries `≤ 2 / 3` gives a matching point. -/
theorem light_lift_point {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hlight : ∀ a b, x a b ≤ 2 / 3) :
    Point (lift x) := by
  have h1 (a b : V) : x a b ≤ 1 := by linarith [hlight a b]
  obtain ⟨hs, hz, hp, hr⟩ := lift_point_fields hx h1
  refine ⟨hs, hz, hp, hr, fun S ho => ?_⟩
  by_cases he : ∀ a, slot0 a ∈ S ↔ slot1 a ∈ S
  · exact (light_blossom hx hlight S (defects_odd S ho he) _).trans
      (blossom_cut_le hx S he)
  exact (not_forall.mp he).elim fun a ha => slots_cut hx h1 S a ha

/-- A subtour-feasible matrix with all entries `≤ 2 / 3` is in the convex hull of two-factors. -/
theorem light_two_factors {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hlight : ∀ a b, x a b ≤ 2 / 3) :
    x ∈ convexHull ℝ {y | TwoFactor y} :=
  twoFactor_mixture hx (light_lift_point hx hlight)

#print axioms light_blossom
#print axioms light_lift_point
#print axioms light_two_factors

end
end FactorGadget
