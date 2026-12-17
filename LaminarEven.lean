import CompatiblePartitions

/-!
# Even distances in a laminar family

The length of a path between two vertices counts the sets with
one of the two vertices. Each partition adds two units of length to pairs
in different parts.
-/

namespace HalfCuts
open Finset Domino CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def across (S : Finset V) (a b : V) : ℕ :=
  if decide (a ∈ S) ≠ decide (b ∈ S) then 1 else 0

omit [Fintype V] in
theorem cast_across (S : Finset V) (a b : V) :
    (across S a b : ℝ) = delta S a b := by
  simp [across,delta]

theorem across_compl (S : Finset V) (a b : V) :
    across Sᶜ a b = across S a b := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [across,ha,hb]

def span (F : Finset (Finset V)) (a b : V) : ℕ := ∑ S ∈ F, across S a b

theorem span_parts (P : Finpartition (univ : Finset V)) (a b : V) :
    span P.parts a b = 2 * step (label P) a b := by
  have he (k : ↥P.parts) : (univ.filter fun v => label P v = k) = k.val := by
    ext v
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h
      rw [← h]
      exact P.mem_part (mem_univ v)
    · intro h
      exact Subtype.ext (P.part_eq_of_mem k.property h)
  have h := fiber_delta_sum (label P) a b
  simp_rw [he] at h
  rw [sum_coe_sort P.parts (fun S => delta S a b)] at h
  suffices (span P.parts a b : ℝ) = (2 * step (label P) a b : ℕ) by exact_mod_cast this
  simp only [span,Nat.cast_sum,cast_across,h,step]
  split <;> norm_num

omit [Fintype V] in
/-- A smallest set with a proper descendant has disjoint children.
An even distance excludes any vertex of the set outside these children. -/
theorem bottom_cluster (F : Finset (Finset V)) (r : V)
    (hf : F.Nonempty) (hn : ∀ S ∈ F, S.Nonempty ∧ r ∉ S)
    (hl : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ a b, Even (span F a b)) :
    ∃ B ∈ F, ∃ C : Finset (Finset V),
      (∀ A, A ∈ C ↔ A ∈ F ∧ A ⊂ B) ∧
      (∀ D ∈ C, ∀ A ∈ C, D ≠ A → Disjoint D A) ∧
      (∀ a ∈ B, ∃ A ∈ C, a ∈ A) ∧ 2 ≤ C.card := by
  classical
  let M := F.filter fun B => ∃ A ∈ F, A ⊂ B
  have hex : M.Nonempty := by
    obtain ⟨A,hA⟩ := hf
    obtain ⟨a,ha⟩ := (hn A hA).1
    by_contra h
    have one : span F a r = 1 := by
      unfold span
      rw [sum_eq_single_of_mem A hA]
      · simp [across,ha,(hn A hA).2]
      intro B hB hne
      have hd : a ∉ B := by
        intro hb
        rcases hl A hA B hB with hd|hab|hba
        · exact disjoint_left.mp hd ha hb
        · exact h ⟨B,mem_filter.mpr ⟨hB,A,hA,Finset.ssubset_iff_subset_ne.mpr ⟨hab,hne.symm⟩⟩⟩
        · exact h ⟨A,mem_filter.mpr ⟨hA,B,hB,Finset.ssubset_iff_subset_ne.mpr ⟨hba,hne⟩⟩⟩
      simp [across,hd,(hn B hB).2]
    simpa [one] using he a r
  obtain ⟨B,hB,hm⟩ := exists_min_image M card hex
  obtain ⟨hb,A,hA,hsub⟩ := mem_filter.mp hB
  let C := F.filter fun D => D ⊂ B
  have hd (D) (hD : D ∈ C) (E) (hE : E ∈ C) (hn' : D ≠ E) : Disjoint D E := by
    obtain ⟨hd,hdb⟩ := mem_filter.mp hD
    obtain ⟨he',heb⟩ := mem_filter.mp hE
    rcases hl D hd E he' with h|h|h
    · exact h
    · exact (not_lt_of_ge (hm E (mem_filter.mpr ⟨he',D,hd,
        Finset.ssubset_iff_subset_ne.mpr ⟨h,hn'⟩⟩)) (card_lt_card heb)).elim
    · exact (not_lt_of_ge (hm D (mem_filter.mpr ⟨hd,E,he',
        Finset.ssubset_iff_subset_ne.mpr ⟨h,hn'.symm⟩⟩)) (card_lt_card hdb)).elim
  have hac : A ∈ C := mem_filter.mpr ⟨hA,hsub⟩
  have cover (b) (hbb : b ∈ B) : ∃ D ∈ C, b ∈ D := by
    apply Classical.byContradiction
    intro h'
    have h (D) (hD : D ∈ C) : b ∉ D := fun hh => h' ⟨D,hD,hh⟩
    obtain ⟨a,ha⟩ := (hn A hA).1
    have hab := hsub.1 ha
    have one : span F a b = 1 := by
      unfold span
      rw [sum_eq_single_of_mem A hA]
      · simp [across,ha,h A hac]
      intro D hD hne
      rcases hl D hD B hb with hi|hi|hi
      · have had : a ∉ D := fun hh => disjoint_left.mp hi hh hab
        have hbd : b ∉ D := fun hh => disjoint_left.mp hi hh hbb
        simp [across,had,hbd]
      · by_cases heq : D = B
        · subst D
          simp [across,hab,hbb]
        have hdc : D ∈ C := mem_filter.mpr ⟨hD,Finset.ssubset_iff_subset_ne.mpr ⟨hi,heq⟩⟩
        have had : a ∉ D := fun hh => disjoint_left.mp (hd D hdc A hac hne) hh ha
        simp [across,had,h D hdc]
      · simp [across,hi hab,hi hbb]
    simpa [one] using he a b
  obtain ⟨b,hbb,hba⟩ := exists_of_ssubset hsub
  obtain ⟨D,hD,hbd⟩ := cover b hbb
  have hne : A ≠ D := fun heq => hba (heq.symm ▸ hbd)
  exact ⟨B,hb,C,fun _ => mem_filter,hd,cover,one_lt_card.mpr ⟨A,hac,D,hD,hne⟩⟩

#print axioms bottom_cluster
end
end HalfCuts
