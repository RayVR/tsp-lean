import JointRankLaw

/-!
# Saturated forest distribution

A tight partition bound gives a distribution of minimal connected completions.
Each nonempty subset of a minimal completion has an odd cut that is constant on the fixed edges.
The mean use of each edge is equal to its budget.
-/

namespace RailBridge

open Finset

/-- Discard edges until each remaining edge is necessary for connectivity. -/
theorem exists_minimal_connecting {V E : Type} [DecidableEq E]
    {g : E → V × V} {T F : Finset E} (hconn : Connected g (T ∪ F)) :
    ∃ S : Finset E, S ⊆ F ∧ Connected g (S ∪ T) ∧
      ∀ e ∈ S, ¬ Connected g (S.erase e ∪ T) := by
  classical
  let C := F.powerset.filter fun K => Connected g (K ∪ T)
  have hF : F ∈ C := by
    simp only [C, mem_filter, mem_powerset, subset_refl, true_and]
    rwa [union_comm]
  obtain ⟨S, hSmem, hSmin⟩ := exists_min_image C Finset.card ⟨F, hF⟩
  have hSsub : S ⊆ F := mem_powerset.mp (mem_filter.mp hSmem).1
  have hSconn : Connected g (S ∪ T) := (mem_filter.mp hSmem).2
  refine ⟨S, hSsub, hSconn, fun e he hconne => ?_⟩
  have hmem : S.erase e ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset e S).trans hSsub), hconne⟩
  exact not_lt_of_ge (hSmin _ hmem) (card_erase_lt_of_mem he)

/-- A cut separates one edge of the specified subset and no fixed edge. -/
theorem minimal_odd_cut {V E : Type} [DecidableEq E]
    {g : E → V × V} {T S : Finset E}
    (hconn : Connected g (S ∪ T))
    (hmin : ∀ e ∈ S, ¬ Connected g (S.erase e ∪ T))
    {A : Finset E} (hA : A ⊆ S) (hne : A.Nonempty) :
    ∃ u : V → Bool,
      (∀ e ∈ T, u (g e).1 = u (g e).2) ∧
      Odd (A.filter fun e => u (g e).1 ≠ u (g e).2).card := by
  classical
  obtain ⟨e, heA⟩ := hne
  have heS : e ∈ S := hA heA
  have hnot := hmin e heS
  simp only [Connected] at hnot
  push_neg at hnot
  obtain ⟨u, hu, a, b, hab⟩ := hnot
  have huT : ∀ q ∈ T, u (g q).1 = u (g q).2 :=
    fun q hq => hu q (mem_union_right _ hq)
  have huErase : ∀ q ∈ S, q ≠ e → u (g q).1 = u (g q).2 :=
    fun q hq hne => hu q (mem_union_left _ (mem_erase.mpr ⟨hne, hq⟩))
  have hue : u (g e).1 ≠ u (g e).2 := by
    intro heq
    apply hab
    apply hconn u
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · by_cases hqe : q = e
      · rwa [hqe]
      · exact huErase q hq hqe
    · exact huT q hq
  refine ⟨u, huT, ?_⟩
  have hfilt : (A.filter fun q => u (g q).1 ≠ u (g q).2) = {e} := by
    ext q
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hqA, hqu⟩
      by_contra hqe
      exact hqu (huErase q (hA hqA) hqe)
    · rintro rfl
      exact ⟨heA, hue⟩
  rw [hfilt, card_singleton]
  exact odd_one

private theorem use_mono {R E : Type} [Fintype R] [DecidableEq E]
    {p : R → ℝ} (hp : ∀ s, 0 ≤ p s) {S F : R → Finset E}
    (hsub : ∀ s, S s ⊆ F s) (e : E) :
    Use p S e ≤ Use p F e := by
  unfold Use
  refine sum_le_sum fun s _ => ?_
  by_cases hS : e ∈ S s
  · simp [hS, hsub s hS]
  · by_cases hF : e ∈ F s
    · simp [hS, hF, hp s]
    · simp [hS, hF]

variable {R V E : Type} [Fintype R] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]

theorem saturated_forest (g : E → V × V) (hg : Connected g univ)
    (T : R → Finset E) (p : R → ℝ) (hp : ∀ s, 0 ≤ p s)
    (b : E → ℝ) (h : PartitionBounds (fun _ => g) T p b)
    (f : R → V → V) (hf : ∀ s, ∀ e ∈ T s, f s (g e).1 = f s (g e).2)
    (hsat : ∑ e, b e ≤ ∑ s, p s * (((univ.image (f s)).card - 1 : ℕ) : ℝ)) :
    ∃ (J : Type) (_ : Fintype J) (z : J → ℝ) (S : J → R → Finset E),
      (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
      (∀ j s, Connected g (S j s ∪ T s)) ∧
      (∀ j s, ∀ A ⊆ S j s, A.Nonempty → ∃ u : V → Bool,
        (∀ e ∈ T s, u (g e).1 = u (g e).2) ∧
        Odd (A.filter fun e => u (g e).1 ≠ u (g e).2).card) ∧
      ∀ e, (∑ j, z j * Use p (S j) e) = b e := by
  obtain ⟨J, hJ, z, F, hz, hz1, hFconn, hFb⟩ :=
    (joint_rank_iff (ends := fun _ : R => g) (S := T) (p := p) (b := b)
      (fun _ => hg) hp).mp h
  choose S hSsub hSconn hSmin using fun j s => exists_minimal_connecting (hFconn j s)
  let b' : E → ℝ := fun e => ∑ j, z j * Use p (S j) e
  have hb'le (e : E) : b' e ≤ b e := by
    refine le_trans ?_ (hFb e)
    exact sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (use_mono hp (hSsub j) e) (hz j)
  have hb'part : PartitionBounds (fun _ => g) T p b' :=
    partition_necessary (ends := fun _ => g) (S := T) (p := p) (b := b')
      hp z S hz hz1 (fun j s => by rw [union_comm]; exact hSconn j s) (fun _ => le_rfl)
  have hlow : (∑ s, p s * (((univ.image (f s)).card - 1 : ℕ) : ℝ)) ≤ ∑ e, b' e :=
    hb'part univ f fun s e he => hf s e (he.resolve_right (not_not.mpr (mem_univ e)))
  have hsum_eq : (∑ e ∈ (univ : Finset E), b' e) = ∑ e ∈ (univ : Finset E), b e :=
    le_antisymm (sum_le_sum fun e _ => hb'le e) (hsat.trans hlow)
  have hbeq : ∀ e, b' e = b e := fun e =>
    (sum_eq_sum_iff_of_le (fun e _ => hb'le e)).mp hsum_eq e (mem_univ e)
  exact ⟨J, hJ, z, S, hz, hz1, hSconn,
    fun j s A hA hne => minimal_odd_cut (hSconn j s) (hSmin j s) hA hne,
    hbeq⟩

#print axioms saturated_forest

end RailBridge
