import NodeBudget

/-!
# The cost at a branch with two terminal directions

A triple can send a terminal label past the branch only if two of its
labels are in one other direction. Otherwise the leg ends at the branch.
A short positive terminal leg then costs at least one unit of error.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ} {L : Multiset (Finset V)}
variable {A B C W : Finset V} {J : Finset (Finset V)} {k : ℕ}

private theorem three_distances {u v w : ℕ}
    (h₁ : 2*k ∣ u+v) (h₂ : 2*k ∣ u+w) (h₃ : 2*k ∣ v+w) :
    k ∣ u ∧ k ∣ v ∧ k ∣ w := by
  have hu : 2*k ∣ 2*u := by
    have h := Nat.dvd_add h₁ h₂
    rw [show u+v+(u+w) = 2*u+(v+w) by omega] at h
    exact (Nat.dvd_add_left h₃).mp h
  have hu' := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hu
  have hdiv : k ∣ 2*k := dvd_mul_left k 2
  exact ⟨hu',(Nat.dvd_add_right hu').mp (hdiv.trans h₁),
    (Nat.dvd_add_right hu').mp (hdiv.trans h₂)⟩

private theorem centered_triple (hk : 0 < k) (q : V → ℕ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hB : B ∈ splitCells L) {w : V} (hw : w ∈ B)
    (hb : ∀ i ∈ W, ¬ k ∣ lengthSum L w i + q i) (a b c : V)
    (hh : ∀ P ∈ cellDirs L B, hits P a b c ≤ 1)
    (ht : triError k q (lengthSum L) a b c < 1) : hits W a b c = 0 := by
  have hj (P : Finset V) (hP : P ∈ cellDirs L B) := hh P hP
  obtain ⟨hab,hac,hbc⟩ := exact_triangle_two_mul hk he ht
  let t := fun i => lengthSum L w i + q i
  have hd (i j : V) (hij : 2*k ∣ lengthSum L i j + q i + q j)
      (hne : ∀ P ∈ cellDirs L B, ¬ (i ∈ P ∧ j ∈ P)) :
      2*k ∣ t i + t j := by
    rwa [show t i + t j = lengthSum L i j + q i + q j by
      unfold t
      have := cellDirs_length_identity hB hw hne
      omega]
  have h₁ := hd a b hab (by
    rintro P hP ⟨ha,hb⟩
    have := hj P hP
    simp [hits,ha,hb] at this
    omega)
  have h₂ := hd a c hac (by
    rintro P hP ⟨ha,hc⟩
    have := hj P hP
    simp [hits,ha,hc] at this)
  have h₃ := hd b c hbc (by
    rintro P hP ⟨hb,hc⟩
    have := hj P hP
    simp [hits,hb,hc] at this)
  obtain ⟨ha',hb',hc'⟩ := three_distances h₁ h₂ h₃
  have hzero (i : V) (hi : k ∣ t i) : i ∉ W := fun h => hb i h hi
  simp [hits,hzero a ha',hzero b hb',hzero c hc']

private theorem two_tips_point {z : ℝ} (ha : A ∈ J) (hc : C ∈ J) (hne : A ≠ C)
    (hp : ∀ P ∈ J, ∀ Q ∈ J, P ≠ Q → Disjoint P Q)
    (hw : ∀ P ∈ J, Disjoint P W) (a b c : V) (hz : 0 ≤ z)
    (he : (∀ P ∈ J, hits P a b c ≤ 1) → z < 1 → hits (W ∪ A ∪ C) a b c = 0) :
    (hits W a b c : ℝ) + sends A a b c + sends C a b c ≤
      (∑ P ∈ J, sends Pᶜ a b c) + 3*z := by
  have hac := hp A ha C hc hne
  have hwa := (hw A ha).symm
  have hwc := (hw C hc).symm
  have hsum : hits (W ∪ A ∪ C) a b c = hits W a b c + hits A a b c + hits C a b c := by
    rw [hits_union_add (disjoint_union_left.mpr ⟨hwc,hac⟩), hits_union_add hwa]
  have hle (T : Finset V) : sends T a b c ≤ (hits T a b c : ℝ) := by
    unfold sends
    split
    · rename_i h
      simp [h]
    · positivity
  have hnon (P : Finset V) (_ : P ∈ J) : 0 ≤ sends Pᶜ a b c := by
    unfold sends
    split <;> norm_num
  by_cases h : ∀ P ∈ J, hits P a b c ≤ 1
  · have hbound : (hits (W ∪ A ∪ C) a b c : ℝ) ≤ 3*z := by
      by_cases hz' : z < 1
      · rw [he h hz', Nat.cast_zero]
        positivity
      · have ht : (hits (W ∪ A ∪ C) a b c : ℝ) ≤ 3 := by
          exact_mod_cast hits_range (W ∪ A ∪ C) a b c
        linarith
    rw [hsum,Nat.cast_add,Nat.cast_add] at hbound
    linarith only [hbound,hle A,hle C,sum_nonneg hnon]
  push_neg at h
  obtain ⟨P,hP,hg⟩ := h
  have hcomp := hits_compl P a b c
  have hlim : (hits Pᶜ a b c : ℝ) ≤ ∑ Q ∈ J, sends Qᶜ a b c := by
    apply le_trans _ (single_le_sum hnon hP)
    unfold sends
    split <;> rename_i ht
    · simp [ht]
    · rw [show hits Pᶜ a b c = 0 by omega]
      simp
  by_cases hpa : P = A
  · subst P
    have hs : sends A a b c = 0 := if_neg (by omega)
    have hr := hits_disjoint (disjoint_union_right.mpr ⟨hw A ha,hac⟩) a b c
    rw [hits_union_add hwc] at hr
    have hx : (hits W a b c : ℝ) + hits C a b c ≤ hits Aᶜ a b c := by
      exact_mod_cast (show hits W a b c + hits C a b c ≤ hits Aᶜ a b c by omega)
    linarith only [hx,hs,hle C,hlim,hz]
  by_cases hpc : P = C
  · subst P
    have hs : sends C a b c = 0 := if_neg (by omega)
    have hr := hits_disjoint (disjoint_union_right.mpr ⟨hw C hc,hac.symm⟩) a b c
    rw [hits_union_add hwa] at hr
    have hx : (hits W a b c : ℝ) + hits A a b c ≤ hits Cᶜ a b c := by
      exact_mod_cast (show hits W a b c + hits A a b c ≤ hits Cᶜ a b c by omega)
    linarith only [hx,hs,hle A,hlim,hz]
  have hr := hits_disjoint (disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨hw P hP,hp P hP A ha hpa⟩,hp P hP C hc hpc⟩) a b c
  have hx : (hits (W ∪ A ∪ C) a b c : ℝ) ≤ hits Pᶜ a b c := by
    exact_mod_cast (show hits (W ∪ A ∪ C) a b c ≤ hits Pᶜ a b c by omega)
  rw [hsum,Nat.cast_add,Nat.cast_add] at hx
  linarith only [hx,hle A,hle C,hlim,hz]

/-- The slack on the directions of a single cell uses a subset of all shores. -/
theorem cell_slack_bound (hu : TripleWeights U) (hs : ∀ S ∈ L, large S) (B : Finset V) :
    (∑ P ∈ cellDirs L B, shoreSlack U P) ≤ totalSpare U L := by
  apply le_trans _ (all_shore_slack hu hs)
  exact sum_le_sum_of_subset_of_nonneg (cellDirs_subset_splitSides L B)
    fun _ hP _ => shoreSlack_nonneg hu (splitSide_large hs hP)

/-- A branch has less capacity for nonzero residues if it has two short terminal legs. -/
theorem two_tips_charge (hu : TripleWeights U) (hk : 0 < k) (q : V → ℕ)
    (hs : ∀ S ∈ L, large S)
    (hl : ∀ P ∈ L, ∀ Q ∈ L, Disjoint P Q ∨ P ⊆ Q ∨ Q ⊆ P)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hB : B ∈ splitCells L) {w : V} (hw : w ∈ B)
    (ha : A ∈ cellDirs L B) (hc : C ∈ cellDirs L B) (hne : A ≠ C)
    (hsub : W ⊆ B)
    (hb : ∀ i ∈ W ∪ A ∪ C, ¬ k ∣ lengthSum L w i + q i) :
    3 * (W.card : ℝ) + 4 ≤ 2 * (cellDirs L B).card +
        3 * (weigh U (triError k q (lengthSum L)) + totalSpare U L) := by
  have h : weigh U ((fun a b c => (hits W a b c : ℝ)) + sends A + sends C) ≤
      weigh U ((∑ P ∈ cellDirs L B, sends Pᶜ) + (3:ℝ) • triError k q (lengthSum L)) := by
    apply weigh_le hu
    intro a b c
    simp only [Pi.add_apply,sum_apply,Pi.smul_apply,smul_eq_mul]
    exact two_tips_point ha hc hne (fun _ hi _ hj => cellDirs_pairwise_disjoint hl hB hi hj)
      (fun _ hi => (mem_cellDirs.mp hi).2.1.mono_right hsub) a b c
      (triError_nonneg _ _ _ _ _ _) (centered_triple hk q he hB hw hb a b c)
  rw [map_add,map_add,weigh_hits hu,map_add,map_sum,map_smul,smul_eq_mul] at h
  have hlrg (P) (hP : P ∈ cellDirs L B) := splitSide_large hs (mem_cellDirs.mp hP).1
  have hn (P) (hP : P ∈ cellDirs L B) : 0 ≤ shoreSlack U Pᶜ :=
    shoreSlack_nonneg hu ⟨(hlrg P hP).2,by simpa using (hlrg P hP).1⟩
  have hsum : ∑ P ∈ cellDirs L B, weigh U (sends Pᶜ) ≤
      ∑ P ∈ cellDirs L B, (2 + 2 * shoreSlack U P) := by
    apply sum_le_sum
    intro P hP
    rw [weigh_two_inside hu]
    exact sub_le_self _ (hn P hP)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hsum
  have hlow (P) (hP : P ∈ cellDirs L B) : 2 - shoreSlack U P ≤ weigh U (sends P) := by
    have hh := weigh_two_inside hu Pᶜ
    rw [compl_compl] at hh
    linarith only [hh,hn P hP]
  have hpair : ∑ P ∈ ({A,C} : Finset (Finset V)), shoreSlack U P ≤
      ∑ P ∈ cellDirs L B, shoreSlack U P :=
    sum_le_sum_of_subset_of_nonneg (insert_subset ha (singleton_subset_iff.mpr hc))
      (fun _ hP _ => shoreSlack_nonneg hu (hlrg _ hP))
  rw [sum_pair hne] at hpair
  linarith only [h,hsum,hpair,hlow A ha,hlow C hc,cell_slack_bound hu hs B]

end
end HalfCuts
