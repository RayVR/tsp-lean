import IdlePrice

/-!
# Full components at a price maximum

Each edge in a free component must be free at a maximum of `priceExcess`.
A price change for this edge preserves the components.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

private lemma keep_parts {F : Finset E}
    (h : ∀ e ∈ F, (paths g X univ).r (g e).1 (g e).2) :
    clusters g (X ∪ F) univ = clusters g X univ := by
  have hp : paths g (X ∪ F) univ = paths g X univ := by
    ext u v
    constructor
    · intro hu f hf
      refine hu f fun e he => ?_
      obtain ⟨he',hi⟩ := mem_inter.mp he
      exact (mem_union.mp he').elim (fun ht => hf e (mem_inter.mpr ⟨ht,hi⟩))
        (fun ht => h e ht f hf)
    · intro hu f hf
      exact hu f fun e he => hf e (mem_inter.mpr
        ⟨mem_union_left F (mem_inter.mp he).1, (mem_inter.mp he).2⟩)
  unfold clusters
  rw [hp]

theorem peak_full {w : Finset E → ℝ}
    (hap : ∀ S, priceExcess g w S ≤ priceExcess g w D)
    {A : Finset V} (ha : A ∈ (clusters g D univ).parts) :
    inside g A ⊆ D := by
  intro e he
  by_contra hed
  obtain ⟨h1, h2⟩ := mem_inside.mp he
  have hrel : (paths g D univ).r (g e).1 (g e).2 :=
    (mem_part.mp (((clusters g D univ).part_eq_of_mem ha h1).symm ▸ h2)).2.2
  have hsum :
      (∑ X, w X * (((clusters g (X ∪ insert e D) univ).parts.card : ℝ) - 1)) =
        ∑ X, w X * (((clusters g (X ∪ D) univ).parts.card : ℝ) - 1) :=
    sum_congr rfl fun X _ => by
      have hh : ∀ i ∈ ({e} : Finset E), (paths g (X ∪ D) univ).r (g i).1 (g i).2 := by
        intro i hi
        rw [mem_singleton.mp hi]
        exact fun f hf => hrel f fun a ha => hf a (mem_inter.mpr
          ⟨mem_union_right X (mem_inter.mp ha).1, (mem_inter.mp ha).2⟩)
      rw [show X ∪ insert e D = (X ∪ D) ∪ {e} by ext; simp; tauto, keep_parts hh]
  have hsdiff : univ \ insert e D = (univ \ D).erase e := by
    ext x
    simp [and_comm]
  have hcard : ((univ \ insert e D).card : ℝ) < ((univ \ D).card : ℝ) := by
    rw [hsdiff]
    exact_mod_cast card_erase_lt_of_mem (mem_sdiff.mpr ⟨mem_univ e, hed⟩)
  have hle := hap (insert e D)
  unfold priceExcess at hle
  linarith only [hle, hsum, hcard]

#print axioms RailBridge.Uniform.peak_full

/-!
# Parallel edges between free components

At most two edges connect two free components at a maximum of `priceExcess`.
The proof uses a minimum cut of four or more.
-/

private lemma mem_inter_border_endpoints {A B : Finset V} {e : E}
    (ha : A ∈ (clusters g D univ).parts)
    (hb : B ∈ (clusters g D univ).parts) (hab : A ≠ B)
    (he : e ∈ border g A ∩ border g B) :
    ((g e).1 ∈ A ∧ (g e).2 ∈ B) ∨ ((g e).1 ∈ B ∧ (g e).2 ∈ A) := by
  have hA := mem_border.mp (mem_inter.mp he).1
  have hB := mem_border.mp (mem_inter.mp he).2
  have hdisj : ∀ v, v ∈ A → v ∉ B := fun v hvA hvB =>
    hab ((clusters g D univ).eq_of_mem_parts ha hb hvA hvB)
  by_cases h1A : (g e).1 ∈ A
  · have h1B : (g e).1 ∉ B := hdisj _ h1A
    have h2B : (g e).2 ∈ B := by tauto
    exact Or.inl ⟨h1A, h2B⟩
  · have h2A : (g e).2 ∈ A := by tauto
    have h2B : (g e).2 ∉ B := hdisj _ h2A
    have h1B : (g e).1 ∈ B := by tauto
    exact Or.inr ⟨h1B, h2A⟩

private lemma paths_of_part {A : Finset V}
    (ha : A ∈ (clusters g D univ).parts) {u v : V} (hu : u ∈ A) (hv : v ∈ A) :
    (paths g (X ∪ D) univ).r u v := by
  have hJ : Joins g (X ∪ D) A := joins_mono (mem_clusters.mp ha).2.2.1 subset_union_right
  intro f hf
  exact hJ u hu v hv f fun e he =>
    hf e (mem_inter.mpr ⟨(mem_inter.mp he).1, mem_inside.mpr ⟨mem_univ _, mem_univ _⟩⟩)

private lemma clusters_union_eq_of_not_disjoint {A B : Finset V} {F : Finset E}
    (ha : A ∈ (clusters g D univ).parts)
    (hb : B ∈ (clusters g D univ).parts) (hab : A ≠ B)
    (hF : F ⊆ border g A ∩ border g B) (hnd : ¬ Disjoint X F) :
    (clusters g (X ∪ (D ∪ F)) univ).parts = (clusters g (X ∪ D) univ).parts := by
  obtain ⟨e₀, he₀X, he₀F⟩ := not_disjoint_iff.mp hnd
  have he₀r : (paths g (X ∪ D) univ).r (g e₀).1 (g e₀).2 := fun _ hf =>
    hf e₀ (mem_inter.mpr ⟨mem_union_left _ he₀X, mem_inside.mpr ⟨mem_univ _, mem_univ _⟩⟩)
  have hAB : ∀ u ∈ A, ∀ v ∈ B, (paths g (X ∪ D) univ).r u v := by
    intro u hu v hv
    rcases mem_inter_border_endpoints ha hb hab (hF he₀F) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (paths g (X ∪ D) univ).iseqv.trans
        ((paths g (X ∪ D) univ).iseqv.trans (paths_of_part ha hu h1) he₀r)
        (paths_of_part hb h2 hv)
    · exact (paths g (X ∪ D) univ).iseqv.trans
        ((paths g (X ∪ D) univ).iseqv.trans (paths_of_part ha hu h2)
          ((paths g (X ∪ D) univ).iseqv.symm he₀r))
        (paths_of_part hb h1 hv)
  have hp : ∀ e ∈ F, (paths g (X ∪ D) univ).r (g e).1 (g e).2 := by
    intro e he
    rcases mem_inter_border_endpoints ha hb hab (hF he) with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact hAB _ h1 _ h2
    · exact (paths g (X ∪ D) univ).iseqv.symm (hAB _ h2 _ h1)
  rw [← union_assoc, keep_parts hp]

private lemma clusters_union_card_le {A B : Finset V} {F : Finset E}
    (ha : A ∈ (clusters g D univ).parts)
    (hb : B ∈ (clusters g D univ).parts) (hab : A ≠ B)
    (hF : F ⊆ border g A ∩ border g B) :
    (clusters g (X ∪ D) univ).parts.card ≤ (clusters g (X ∪ (D ∪ F)) univ).parts.card + 1 := by
  let P := clusters g (X ∪ D) univ
  let Q := clusters g (X ∪ (D ∪ F)) univ
  obtain ⟨a₀, ha₀⟩ := (clusters g D univ).nonempty_of_mem_parts ha
  obtain ⟨b₀, hb₀⟩ := (clusters g D univ).nonempty_of_mem_parts hb
  have hAP : A ⊆ P.part a₀ := fun v hv =>
    mem_part.mpr ⟨mem_univ _, mem_univ _, paths_of_part ha ha₀ hv⟩
  have hBP : B ⊆ P.part b₀ := fun v hv =>
    mem_part.mpr ⟨mem_univ _, mem_univ _, paths_of_part hb hb₀ hv⟩
  let S := P.parts \ {P.part a₀, P.part b₀}
  have hSQ : S ⊆ Q.parts := by
    intro C hC
    obtain ⟨hCP, hCnot⟩ := mem_sdiff.mp hC
    have hCa : C ≠ P.part a₀ := fun h => hCnot (by simp [h])
    have hCb : C ≠ P.part b₀ := fun h => hCnot (by simp [h])
    obtain ⟨hCne, hCsub, hCJ, hCdisj⟩ := mem_clusters.mp hCP
    refine mem_clusters.mpr ⟨hCne, hCsub,
      joins_mono hCJ (union_subset_union Subset.rfl subset_union_left), ?_⟩
    rw [← union_assoc, disjoint_union_left]
    refine ⟨hCdisj, disjoint_left.mpr fun e heF heC => ?_⟩
    have hnotA : ∀ v ∈ P.part a₀, v ∉ C := fun v hvP hvC =>
      hCa (P.eq_of_mem_parts hCP (P.part_mem.mpr (mem_univ a₀)) hvC hvP)
    have hnotB : ∀ v ∈ P.part b₀, v ∉ C := fun v hvP hvC =>
      hCb (P.eq_of_mem_parts hCP (P.part_mem.mpr (mem_univ b₀)) hvC hvP)
    have hnot : ∀ v, v ∈ A ∨ v ∈ B → v ∉ C := fun v hv =>
      hv.elim (fun h => hnotA v (hAP h)) (fun h => hnotB v (hBP h))
    have h12 := mem_inter_border_endpoints ha hb hab (hF heF)
    have h1 : (g e).1 ∉ C := hnot _ (h12.imp And.left And.left)
    have h2 : (g e).2 ∉ C := hnot _ (h12.imp And.right And.right).symm
    exact (mem_across.mp heC).2.2 (iff_of_false h1 h2)
  have hQa_not : Q.part a₀ ∉ S := fun hmem => by
    obtain ⟨hQP, hQnot⟩ := mem_sdiff.mp hmem
    have heq : Q.part a₀ = P.part a₀ :=
      P.eq_of_mem_parts hQP (P.part_mem.mpr (mem_univ a₀))
        (Q.mem_part_self.mpr (mem_univ a₀)) (P.mem_part_self.mpr (mem_univ a₀))
    exact hQnot (by simp [heq])
  have hins : insert (Q.part a₀) S ⊆ Q.parts :=
    insert_subset (Q.part_mem.mpr (mem_univ a₀)) hSQ
  have hS1 : S.card + 1 ≤ Q.parts.card := by
    rw [← card_insert_of_not_mem hQa_not]
    exact card_le_card hins
  have hP2 : P.parts.card ≤ S.card + 2 := by
    have hle := card_le_card_sdiff_add_card (s := P.parts) (t := {P.part a₀, P.part b₀})
    have hpair : ({P.part a₀, P.part b₀} : Finset (Finset V)).card ≤ 2 := card_le_two
    change P.parts.card ≤ (P.parts \ {P.part a₀, P.part b₀}).card + 2
    omega
  change P.parts.card ≤ Q.parts.card + 1
  omega

private lemma mass_disjoint_three {w : Finset E → ℝ} {A : Finset V} {F : Finset E}
    (hw : VoidLaw g w) (ha : A ∈ (clusters g D univ).parts)
    (hF : F ⊆ border g A) (hFcard : F.card = 3)
    (h4 : ∀ S : Finset V, S.Nonempty → S ≠ univ → 4 ≤ (border g S).card) :
    mass w (fun X => Disjoint X F) = 1 / 8 := by
  have hnonloop : ∀ e ∈ F, (g e).1 ≠ (g e).2 := fun e he => border_off (hF he)
  have huniv : (univ : Finset V).Nonempty :=
    ((clusters g D univ).nonempty_of_mem_parts ha).mono (subset_univ _)
  have hJ : Joins g (univ \ F) univ := by
    rw [joins_iff_cut]
    intro S hSne hSu hdisj
    rw [across_full] at hdisj
    have hsub : border g S ⊆ F := fun e he => by
      by_contra heF
      exact disjoint_left.mp hdisj (mem_sdiff.mpr ⟨mem_univ e, heF⟩) he
    have hle := card_le_card hsub
    have h4S := h4 S hSne hSu.ne
    omega
  have hparts : (clusters g (univ \ F) univ).parts.card = 1 := (joins_iff huniv).mp hJ
  rw [hw.2.2 F hnonloop, hparts, hFcard]
  norm_num

theorem peak_parallel {w : Finset E → ℝ}
    (hw : VoidLaw g w)
    (hap : ∀ S, priceExcess g w S ≤ priceExcess g w D)
    {A B : Finset V} (ha : A ∈ (clusters g D univ).parts)
    (hb : B ∈ (clusters g D univ).parts) (hab : A ≠ B)
    (h4 : ∀ S : Finset V, S.Nonempty → S ≠ univ → 4 ≤ (border g S).card) :
    (border g A ∩ border g B).card ≤ 2 := by
  classical
  by_contra hlt
  have h3 : 3 ≤ (border g A ∩ border g B).card := by omega
  obtain ⟨F, hF, hFcard⟩ := exists_subset_card_eq h3
  have hFA : F ⊆ border g A := hF.trans inter_subset_left
  have hdisjFD : Disjoint F D := by
    have hDA : Disjoint D (border g A) := by
      simpa [across_full] using (mem_clusters.mp ha).2.2.2
    exact hDA.symm.mono_left hFA
  have hmass : mass w (fun X => Disjoint X F) = 1 / 8 :=
    mass_disjoint_three hw ha hFA hFcard h4
  have hsums :
      (∑ X, w X * (((clusters g (X ∪ D) univ).parts.card : ℝ) - 1)) ≤
      (∑ X, w X * (((clusters g (X ∪ (D ∪ F)) univ).parts.card : ℝ) - 1)) +
        mass w (fun X => Disjoint X F) := by
    unfold mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    by_cases hX : Disjoint X F
    · simp only [if_pos hX]
      have hc : ((clusters g (X ∪ D) univ).parts.card : ℝ) ≤
          ((clusters g (X ∪ (D ∪ F)) univ).parts.card : ℝ) + 1 := by
        exact_mod_cast clusters_union_card_le ha hb hab hF
      have hm := mul_le_mul_of_nonneg_left hc (hw.1 X)
      linarith only [hm]
    · simp only [if_neg hX, add_zero]
      rw [clusters_union_eq_of_not_disjoint ha hb hab hF hX]
  have hcard : ((univ \ (D ∪ F)).card : ℝ) + 3 = ((univ \ D).card : ℝ) := by
    exact_mod_cast (show (univ \ (D ∪ F)).card + 3 = (univ \ D).card by
      rw [card_sdiff (subset_univ _), card_sdiff (subset_univ D),
        card_union_of_disjoint hdisjFD.symm, hFcard]
      have hle := card_le_card (subset_univ (D ∪ F))
      rw [card_union_of_disjoint hdisjFD.symm, hFcard] at hle
      omega)
  have hpeak := hap (D ∪ F)
  unfold priceExcess at hpeak
  linarith only [hpeak, hsums, hmass, hcard]

#print axioms RailBridge.Uniform.peak_parallel


end
end RailBridge.Uniform
