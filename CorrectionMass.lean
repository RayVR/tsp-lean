import FourComplements
import JointRankLaw

/-!
# Edge mass from connected even sets

Each edge set `X i` is connected and even, and all edges not in `X i` are in `inside g W`.
Each edge in `border g {v}` for a vertex `v` not in `W` is in each `X i`.
Each cut that divides `W` has two or more edges in each `X i`.
-/

namespace RailBridge.Uniform
open Finset

private lemma border_singleton_subset {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset E} {W : Finset V} {v : V}
    (hd : Sᶜ ⊆ inside g W) (hv : v ∉ W) : border g {v} ⊆ S := by
  intro e he
  by_contra hS
  obtain ⟨h1, h2⟩ := mem_inside.mp (hd (mem_compl.mpr hS))
  have hb := mem_border.mp he
  simp only [mem_singleton] at hb
  by_cases he1 : (g e).1 = v
  · exact hv (he1 ▸ h1)
  · have he2 : (g e).2 = v := by tauto
    exact hv (he2 ▸ h2)

private lemma two_le_inter_border {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset E} (hc : Connected g S) (he : EvenState g S)
    {W U : Finset V} (hne : (W ∩ U).Nonempty) (hnsub : ¬ W ⊆ U) :
    2 ≤ (S ∩ border g U).card := by
  obtain ⟨k, hk⟩ := even_inter_border he U
  have hpos : 0 < (S ∩ border g U).card := by
    by_contra h0
    have hempty : S ∩ border g U = ∅ := card_eq_zero.mp (by omega)
    have hf : ∀ e ∈ S, decide ((g e).1 ∈ U) = decide ((g e).2 ∈ U) := by
      intro e heS
      have hb : e ∉ border g U := fun hb => by
        have : e ∈ S ∩ border g U := mem_inter.mpr ⟨heS, hb⟩
        simp [hempty] at this
      simpa [mem_border] using hb
    obtain ⟨u, hu⟩ := hne
    obtain ⟨w, _, hwU⟩ := not_subset.mp hnsub
    have heq := hc (fun x => decide (x ∈ U)) hf u w
    simp [(mem_inter.mp hu).2, hwU] at heq
  omega

/-- Give the three results for `Use p X` on edges, cuts of vertices not in `W`, and cuts that divide `W`. -/
theorem correction_mass {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    (g : E → V × V) (X : I → Finset E) (hc : ∀ i, Connected g (X i))
    (he : ∀ i, EvenState g (X i)) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (W : Finset V)
    (hd : ∀ i, (X i)ᶜ ⊆ inside g W) (h4 : ∀ v ∉ W, (border g {v}).card = 4) :
    (∀ e, 0 ≤ Use p X e) ∧ (∀ v ∈ Wᶜ, (∑ e ∈ border g {v}, Use p X e) = 4) ∧
    (∀ U : Finset V, (W ∩ U).Nonempty → ¬ W ⊆ U →
      2 ≤ ∑ e ∈ border g U, Use p X e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl
  · intro v hv
    have hvW : v ∉ W := mem_compl.mp hv
    rw [use_sum]
    have hcard (i : I) : ((X i ∩ border g {v}).card : ℝ) = 4 := by
      rw [inter_eq_right.mpr (border_singleton_subset (hd i) hvW), h4 v hvW]
      norm_num
    simp_rw [hcard, ← sum_mul, h1, one_mul]
  · intro U hne hnsub
    rw [use_sum]
    calc
      (2 : ℝ) = (∑ i, p i) * 2 := by rw [h1, one_mul]
      _ = ∑ i, p i * 2 := sum_mul _ _ _
      _ ≤ ∑ i, p i * ((X i ∩ border g U).card : ℝ) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
        exact_mod_cast two_le_inter_border (hc i) (he i) hne hnsub

#print axioms correction_mass

end RailBridge.Uniform
