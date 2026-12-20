import SaturatedForest

/-!
# Selection of one connector

A weighted sum of state costs gives one state with positive weight below the bound.
A minimal completion for this state is disjoint from the fixed edges and has odd cuts.
-/

namespace RailBridge

open Finset

theorem select_connector {V E Ω : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype Ω]
    (g : E → V × V) (hg : Connected g univ) (T : Ω → Finset E)
    (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : 0 < ∑ i, p i)
    (b : E → ℝ) (hpart : PartitionBounds (fun _ => g) T p b)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (Q : Ω → ℝ) (B : ℝ)
    (hcost : (∑ e, b e * w e) + (∑ i, p i * ((∑ e ∈ T i, w e) / 2)) +
      (∑ i, p i * Q i) ≤ (∑ i, p i) * B) :
    ∃ (i : Ω) (S : Finset E), 0 < p i ∧ Disjoint S (T i) ∧
      (∀ R ⊆ S, R.Nonempty → ∃ f : V → Bool,
        (∀ e ∈ T i, f (g e).1 = f (g e).2) ∧
        Odd (R.filter fun e => f (g e).1 ≠ f (g e).2).card) ∧
      Connected g (S ∪ T i) ∧
      (∑ e ∈ S, w e) + (∑ e ∈ T i, w e) / 2 + Q i ≤ B := by
  obtain ⟨F, hFconn, hFcost⟩ := joint_fee (fun _ : Ω => hg) hp hpart w hw
  let score : Ω → ℝ := fun i =>
    (∑ e ∈ F i, w e) + (∑ e ∈ T i, w e) / 2 + Q i
  have htot : (∑ i, p i * score i) ≤ ∑ i, p i * B := by
    calc
      (∑ i, p i * score i)
        = (∑ i, p i * ∑ e ∈ F i, w e) +
          (∑ i, p i * ((∑ e ∈ T i, w e) / 2)) +
          (∑ i, p i * Q i) := by
          simp only [score, mul_add, sum_add_distrib]
      _ ≤ (∑ e, b e * w e) +
          (∑ i, p i * ((∑ e ∈ T i, w e) / 2)) +
          (∑ i, p i * Q i) := by
          linarith [hFcost]
      _ ≤ (∑ i, p i) * B := hcost
      _ = ∑ i, p i * B := sum_mul _ _ _
  have hex : ∃ i : Ω, 0 < p i ∧ score i ≤ B := by
    by_contra! hall
    have hpos : ∃ i₀ : Ω, 0 < p i₀ := by
      by_contra! hle
      have hzero : (∑ i, p i) ≤ 0 := sum_nonpos fun i _ => hle i
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos
    have hlt : (∑ i, p i * B) < ∑ i, p i * score i := by
      refine sum_lt_sum (fun i _ => ?_) ⟨i₀, mem_univ _, ?_⟩
      · rcases eq_or_lt_of_le (hp i) with hpi | hpi
        · simp [← hpi]
        · exact (mul_lt_mul_of_pos_left (hall i hpi) hpi).le
      · exact mul_lt_mul_of_pos_left (hall i₀ hi₀) hi₀
    exact not_lt_of_ge htot hlt
  obtain ⟨i, hpi, hscore⟩ := hex
  obtain ⟨S, hSsub, hSconn, hSmin⟩ := exists_minimal_connecting (hFconn i)
  have hdisj : Disjoint S (T i) := by
    refine disjoint_left.mpr fun e heS heT => hSmin e heS ?_
    have heq : S.erase e ∪ T i = S ∪ T i := by
      ext x
      simp only [mem_union, mem_erase]
      constructor
      · rintro (⟨_, hxS⟩ | hxT)
        · exact Or.inl hxS
        · exact Or.inr hxT
      · rintro (hxS | hxT)
        · by_cases hxe : x = e
          · exact Or.inr (hxe ▸ heT)
          · exact Or.inl ⟨hxe, hxS⟩
        · exact Or.inr hxT
    rwa [heq]
  have hSw : (∑ e ∈ S, w e) ≤ ∑ e ∈ F i, w e :=
    sum_le_sum_of_subset_of_nonneg hSsub fun e _ _ => hw e
  dsimp only [score] at hscore
  exact ⟨i, S, hpi, hdisj,
    fun R hR hne => minimal_odd_cut hSconn hSmin hR hne,
    hSconn, by linarith [hSw, hscore]⟩

#print axioms select_connector

end RailBridge
