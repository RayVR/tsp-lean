import CycleMixtures.Tours
import Prescribed.Separators
import CycleMidpoint.Contacts
import IncidenceFlow

/-!
# The cut allowance for long components

For a cut with four, six or eight exits, use the smaller total weight.
At ten exits the whole charge fits. Larger cuts also suffice.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

open Paired TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {L : ℝ}

/-- Each size limit applies to the smaller side of the cut. -/
def ShortSides (g : E → V × V) (L : ℝ) : Prop :=
  ∀ S : Finset V, let s : ℝ := min S.card (univ \ S).card
    ((border g S).card = 4 → s ≤ 1) ∧
    ((border g S).card = 6 → 38*s ≤ 16*L+17) ∧
    ((border g S).card = 8 → 38*s ≤ 28*L+6)

private theorem cost (hL : 3 ≤ L) {k : ℕ} {s : ℝ} (hk : 2 ≤ k)
    (h2 : k = 2 → s ≤ 1) (h3 : k = 3 → 38*s ≤ 16*L+17)
    (h4 : k = 4 → 38*s ≤ 28*L+6) :
    2 * (32*L-80) * (1 / (2 : ℝ)^k) + 38 * min L s ≤ (8*L-1) * k := by
  by_cases hn : 5 ≤ k
  · have hlo : 32 ≤ (2:ℝ)^k :=
      calc
        _ = (2:ℝ)^5 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
    have hp := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hlo)
      (by linarith : 0 ≤ 2 * (32*L-80))
    have ht := mul_le_mul_of_nonneg_left (show (5:ℝ) ≤ k by exact_mod_cast hn)
      (show 0 ≤ 8*L-1 by linarith)
    linarith [min_le_left L s]
  interval_cases k
  · norm_num at h2 ⊢
    linarith [min_le_right L s]
  · norm_num at h3 ⊢
    linarith [min_le_right L s]
  · norm_num at h4 ⊢
    linarith [min_le_right L s]

omit [DecidableEq E] in
theorem ShortSides.fits (hs : ShortSides g L) (hg : Quartic g) (hL : 3 ≤ L) :
    Fits g (fun _ => 2/L) ((32*L-80)/(51*L-80)) ((8*L-1)/(51*L-80)) := by
  intro S hn hne k hc
  have hk : 2 ≤ k := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy⟩ := not_forall.mp (fun h => hne (eq_univ_of_forall h))
    have hb := hg.cuts (fun v => decide (v ∈ S)) ⟨x,y,by simp [hx,hy]⟩
    rw [card_border_boundary] at hc
    omega
  let s : ℝ := min S.card (univ \ S).card
  have ht := cost (s := s) hL hk (fun h => (hs S).1 (by omega))
    (fun h => (hs S).2.1 (by omega)) (fun h => (hs S).2.2 (by omega))
  have hpos : 0 < L := by linarith
  have hd : 0 < 51*L-80 := by linarith
  have hnz : 0 ≤ 2 / L := by positivity
  have hm : min 2 (min (∑ _ ∈ S, (2 : ℝ)/L) (∑ _ ∈ univ \ S, (2 : ℝ)/L)) =
      min L s * (2/L) := by
    simp only [sum_const,nsmul_eq_mul,s]
    rw [min_mul_of_nonneg _ _ hnz, show L * (2/L) = 2 by field_simp]
    rw [min_mul_of_nonneg _ _ hnz]
  rw [hm]
  calc
    _ = (2 * (32*L-80) * (1 / (2 : ℝ)^k) + 38 * min L s)/(51*L-80) := by
      field_simp
      ring
    _ ≤ _ := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right ht hd.le

theorem quartic_joins (hg : Quartic g) : Joins g univ univ :=
    fun x _ y _ f he => connected_of_four_cuts hg.cuts f (fun e h => he e
      (mem_inter.mpr ⟨h,mem_inside.mpr ⟨mem_univ _,mem_univ _⟩⟩)) x y

theorem ratio_eq (hL : 3 ≤ L) :
    (67*L-82)/(51*L-80) = 1 + 2*((8*L-1)/(51*L-80)) := by
  have hd : 0 < 51*L-80 := by linarith
  field_simp
  ring

variable [Nontrivial V]

/-- A bound on the expected mass at each vertex suffices for all metrics. -/
theorem marked_tours (r : V) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ShortSides g L) (hL : 3 ≤ L)
    {I : Type} [Fintype I] {X : I → Finset E} {u v : I → V → ℝ} {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hx : ∀ i, EvenState g (X i))
    (hu : ∀ i, Covers g (X i) (u i)) (hv : ∀ i, Covers g (univ \ X i) (v i))
    (hw : ∀ z, ∑ i, p i * (u i z + v i z) ≤ 2/L) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (67*L-82)/(51*L-80) * objective c (graphPoint 4 g) := by
  have hd : 0 < 51*L-80 := by linarith
  have h0 : 0 ≤ (32*L-80)/(51*L-80) := div_nonneg (by linarith) hd.le
  have ha : (32*L-80)/(51*L-80) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hb : 0 ≤ (8*L-1)/(51*L-80) := div_nonneg (by linarith) hd.le
  rw [ratio_eq hL]
  exact ⟨hg.feasible hl,(hs.fits hg hL).tours r (quartic_joins hg) (CycleMidpoint.quartic_even hg)
    h0 ha hb hp ht hx hu hv hw⟩

/-- The factor is below four thirds above the length threshold. -/
theorem strict_ratio (hL : 74 / 3 < L) : (67*L-82)/(51*L-80) < 4/3 :=
  (div_lt_iff₀ (by linarith : 0 < 51*L-80)).mpr (by linarith)

#print axioms marked_tours
#print axioms strict_ratio

end
end RailBridge.CycleMixture
