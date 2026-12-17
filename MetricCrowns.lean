import CrownCertificate
import OrientedMix
import MetricCliqueTrees

/-!
# The metric crown bound

For all crowns with 4k or more cells the cost factor is
`1 + (k - 1) / (k * (6*k - 7))`. This equals 11/10 for k = 2.
-/

namespace Crown
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {k m : ℕ}

def Strengthened (m : ℕ) (x : V → V → ℝ) : Prop :=
  SubtourFeasible x ∧ ∀ k, m ≤ k → ∀ f : V → Cell k, Function.Surjective f →
    target k ≤ objective (fun a b => price (f a) (f b)) x

def rate (k : ℕ) : ℝ := ((k : ℝ)-1) / ((k : ℝ)*(6*k-7))

theorem rate_two : rate 2 = 1/10 := by norm_num [rate]

private theorem denom_pos (hk : 2 ≤ k) : 0 < (k : ℝ)*(6*k-7) := by
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  exact mul_pos (by linarith) (by linarith)

theorem rate_pos (hk : 2 ≤ k) : 0 < rate k := by
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  exact div_pos (by linarith) (denom_pos hk)

theorem rate_antitone (hm : 2 ≤ m) (hkm : m ≤ k) : rate k ≤ rate m := by
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hkm' : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkm
  apply (div_le_div_iff₀ (denom_pos (hm.trans hkm)) (denom_pos hm)).mpr
  have hp : 0 ≤ 6*((m : ℝ)-1)*(k-1)+1 := by
    have h1 : 0 ≤ (m : ℝ)-1 := by linarith
    have h2 : 0 ≤ (k : ℝ)-1 := by linarith
    positivity
  linarith only [mul_nonneg (sub_nonneg.mpr hkm') hp]

theorem rate_exact (hk : 2 ≤ k) : (1 + rate k) * base k = target k := by
  have hb : base k = 2*((k : ℝ)*(6*k-7)) := by unfold base; ring
  rw [hb,add_mul,one_mul,rate,mul_left_comm (_/_) 2,div_mul_cancel₀ _ (denom_pos hk).ne']
  unfold target
  ring

theorem of_oriented (hm : 2 ≤ m) {x : V → V → ℝ} (hx : SubtourFeasible x)
    {r : ℝ} (hr : rate m ≤ r)
    (h : ∀ {J : Type} [Fintype J] {S : J → Finset V} {w : J → ℝ} {R d : V → V → ℝ},
      OrientedBound S w R d → (1+r)*(∑ j, w j) ≤ objective d x) :
    Strengthened m x := by
  refine ⟨hx,?_⟩
  intro k hkm f hf
  have hk := hm.trans hkm
  obtain ⟨S,w,ho,he⟩ := certificate hk hf
  rw [← rate_exact hk,← he]
  exact (mul_le_mul_of_nonneg_right (add_le_add (le_refl 1) ((rate_antitone hm hkm).trans hr))
    (sum_nonneg fun j _ => ho.weights j)).trans (h ho)

/-- One solution satisfies each crown of the specified minimum size. -/
theorem metric_crowns (hm : 2 ≤ m) {c x : V → V → ℝ} (cs : ∀ a b, c a b = c b a)
    (ct : ∀ a b d, c a d ≤ c a b + c b d) (hx : SubtourFeasible x) :
    ∃ y, Strengthened m y ∧ objective c y ≤ (1+rate m) * objective c x := by
  have hr := (rate_pos hm).le
  have hu := rate_antitone (m := 2) le_rfl hm
  rw [rate_two] at hu
  by_cases hn : 3 ≤ Fintype.card V
  · obtain ⟨y,hy,hcost,hb⟩ := oriented_mixture hx hn hr (by linarith)
    exact ⟨y,of_oriented hm hy le_rfl hb,hcost c cs ct⟩
  · refine ⟨x,⟨hx,?_⟩,le_mul_of_one_le_left
      (objective_nonneg_of_entries hx (cost_nonneg cs ct)) (le_add_of_nonneg_right hr)⟩
    intro k hk f hf
    have hcard := Fintype.card_le_of_surjective f hf
    rw [card_cells] at hcard
    omega

#print axioms metric_crowns
end
end Crown
