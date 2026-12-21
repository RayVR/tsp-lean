import FractionalShore
import WalkAverage
import ReservePartition

/-!
# Tour budget from a two-edge reserve

Reserve at most two edges inside `K` for the parity correction.
The `fractional_shore` theorem adds the cut weight on `Xᶜ` and `R`.
The mean of one copy of the first tour and two of the second gives the bound.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

/-- Use a connected even set `X` and a two-edge reserve `R` to get the `2 / 3` tour budget. -/
theorem two_link_reserve {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] (r : V) (g : E → V × V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (X : Finset E) (hc : Connected g X) (he : EvenState g X) (K : Finset V)
    (hi : ∀ e, (g e).1 ∉ K → (g e).2 ∈ K)
    (hd : ∀ v ∉ K, (border g {v}).card = 4)
    (R : Finset E) (hr : R.card ≤ 2) (hiR : R ⊆ inside g K)
    (hcut : ∀ U : Finset V, (K ∩ U).Nonempty → ¬ K ⊆ U →
      2 ≤ (Xᶜ ∩ border g U).card + (R ∩ border g U).card) :
    TourBudget g r (fun _ => 2 / 3) := by
  let rInd : E → ℝ := fun e => if e ∈ R then 1 else 0
  let x : E → ℝ := fun e => (1 - rInd e) / 2
  let a : E → ℝ := fun e => (if e ∈ Xᶜ then (1 : ℝ) else 0) + rInd e
  have hrInd : ∀ e, 0 ≤ rInd e ∧ rInd e ≤ 1 := fun e => by
    by_cases h : e ∈ R <;> simp [rInd, h]
  have hsumR : ∑ e, rInd e ≤ 2 := by
    have hcard : (R.card : ℝ) ≤ 2 := by exact_mod_cast hr
    simpa [rInd] using hcard
  have hshore : TourBudget g r (fun e => x e + a e / 2) :=
    fractional_shore r g hl univ K ⟨r, mem_univ r⟩
      x
      (fun e => by
        have ⟨h0, h1⟩ := hrInd e
        dsimp only [x]
        constructor <;> linarith)
      (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
      (fun e _ h1 => by
        have h1' : (g e).1 ∉ K := (mem_sdiff.mp h1).2
        exact fun h2 => (mem_sdiff.mp h2).2 (hi e h1'))
      (fun v hv => by
        have hvK : v ∉ K := (mem_sdiff.mp hv).2
        have hzero : ∀ e ∈ border g {v}, x e = 1 / 2 := fun e he => by
          have heR : e ∉ R := fun hR => by
            obtain ⟨h1, h2⟩ := mem_inside.mp (hiR hR)
            have hne1 : (g e).1 ≠ v := fun h => hvK (h ▸ h1)
            have hne2 : (g e).2 ≠ v := fun h => hvK (h ▸ h2)
            exact (mem_border.mp he) (by simp [hne1, hne2])
          simp [x, rInd, heR]
        rw [sum_congr rfl hzero, sum_const, nsmul_eq_mul, hd v hvK]
        norm_num)
      (fun t => reserve_partition g h4 rInd hrInd hsumR t)
      a
      (fun e => add_nonneg (by split_ifs <;> norm_num) (hrInd e).1)
      (fun v hv => by simp at hv)
      (fun e h1 _ => by simp at h1)
      (fun U hne hsub => by
        have hsum : ∑ e ∈ border g U, a e =
            ((Xᶜ ∩ border g U).card : ℝ) + ((R ∩ border g U).card : ℝ) := by
          rw [sum_add_distrib]
          simp only [rInd, sum_boole, filter_mem_eq_inter]
          rw [inter_comm (border g U) Xᶜ, inter_comm (border g U) R]
        rw [hsum]
        exact_mod_cast hcut U hne hsub)
  have hres : TourBudget g r (fun e => (2 - (if e ∈ X then (1 : ℝ) else 0)) / 2) := by
    have hfun : (fun e => x e + a e / 2) =
        (fun e => (2 - (if e ∈ X then (1 : ℝ) else 0)) / 2) := by
      funext e
      by_cases hX : e ∈ X <;> by_cases hR : e ∈ R <;>
        simp [x, a, rInd, hX, hR] <;> ring
    rwa [← hfun]
  have hwalk := walk_average r g (fun _ : Unit => X) (fun _ => hc) (fun _ => he)
    (fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun e => 2 - (if e ∈ X then (1 : ℝ) else 0)) (fun _ => 1 / 2)
    hres (fun e => by simp [Use]; ring_nf; norm_num)
  have htwo : (fun _ : E => (4 / 3 : ℝ) * (1 / 2)) = (fun _ => 2 / 3) := by
    funext _
    norm_num
  rwa [htwo] at hwalk

#print axioms two_link_reserve

end RailBridge.Uniform
