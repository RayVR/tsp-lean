import EvenComponents

/-!
# Edge counts on a partition

An edge between two parts contributes two to the sum of their cut sizes.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] [DecidableEq V] in
private lemma card_eq_sum_ite (S : Finset E) :
    S.card = ∑ e : E, if e ∈ S then 1 else 0 := by
  rw [← card_filter, filter_mem_eq_inter, univ_inter]

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma mem_part_iff {P : Finpartition U} {A : Finset V} {v : V}
    (hA : A ∈ P.parts) (hv : v ∈ U) : v ∈ A ↔ A = P.part v :=
  ⟨fun h => (P.part_eq_of_mem hA h).symm, fun h => h ▸ P.mem_part_self.mpr hv⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma sum_border_pair (P : Finpartition U) (u v : V) :
    ∑ A ∈ P.parts, (if ¬ (u ∈ A ↔ v ∈ A) then 1 else 0) =
      (if ¬ (u ∈ U ↔ v ∈ U) then 1 else 0) +
        if (u ∈ U ∧ v ∈ U) ∧ P.part u ≠ P.part v then 2 else 0 := by
  have one_in {x y : V} (hx : x ∈ U) (hy : y ∉ U) :
      ∑ A ∈ P.parts, (if ¬ (x ∈ A ↔ y ∈ A) then 1 else 0) = 1 := by
    have hsum :
        (∑ A ∈ P.parts, if ¬ (x ∈ A ↔ y ∈ A) then 1 else 0) =
          ∑ A ∈ P.parts, if A = P.part x then 1 else 0 :=
      sum_congr rfl fun A hA => by
        have hyA : y ∉ A := fun h => hy (P.le hA h)
        simp [mem_part_iff hA hx, hyA]
    rw [hsum, sum_ite_eq', if_pos (P.part_mem.mpr hx)]
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
  · have hsum :
        (∑ A ∈ P.parts, if ¬ (u ∈ A ↔ v ∈ A) then 1 else 0) =
          ∑ A ∈ P.parts, if ¬ (A = P.part u ↔ A = P.part v) then 1 else 0 :=
      sum_congr rfl fun A hA => by simp [mem_part_iff hA hu, mem_part_iff hA hv]
    rw [hsum]
    by_cases hne : P.part u = P.part v
    · simp [hu, hv, hne]
    · have hsplit :
          (∑ A ∈ P.parts, if ¬ (A = P.part u ↔ A = P.part v) then 1 else 0) =
            ∑ A ∈ P.parts,
              ((if A = P.part u then 1 else 0) + if A = P.part v then 1 else 0) := by
        refine sum_congr rfl fun A _ => ?_
        by_cases ha1 : A = P.part u <;> by_cases ha2 : A = P.part v <;> simp_all
      rw [hsplit, sum_add_distrib, sum_ite_eq', sum_ite_eq',
        if_pos (P.part_mem.mpr hu), if_pos (P.part_mem.mpr hv)]
      simp [hu, hv, hne]
  · rw [one_in hu hv]
    simp [hu, hv]
  · simpa [iff_comm, hu, hv] using one_in hv hu
  · have hsum : (∑ A ∈ P.parts, if ¬ (u ∈ A ↔ v ∈ A) then 1 else 0) = 0 :=
      sum_eq_zero fun A hA => by
        have huA : u ∉ A := fun h => hu (P.le hA h)
        have hvA : v ∉ A := fun h => hv (P.le hA h)
        simp [huA, hvA]
    rw [hsum]
    simp [hu, hv]

omit [Fintype V] [DecidableEq E] in
theorem border_sum (U : Finset V) (P : Finpartition U) :
    ∑ A ∈ P.parts, (border g A).card =
      (border g U).card + 2 * ((inside g U).filter fun e =>
        P.part (g e).1 ≠ P.part (g e).2).card := by
  simp_rw [border, inside, filter_filter, card_filter]
  rw [sum_comm]
  calc
    ∑ e : E, ∑ A ∈ P.parts, (if ¬ ((g e).1 ∈ A ↔ (g e).2 ∈ A) then 1 else 0)
        = ∑ e : E, ((if ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) then 1 else 0) +
            if ((g e).1 ∈ U ∧ (g e).2 ∈ U) ∧ P.part (g e).1 ≠ P.part (g e).2 then 2 else 0) :=
      sum_congr rfl fun e _ => sum_border_pair P (g e).1 (g e).2
    _ = (∑ e : E, if ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) then 1 else 0) +
          2 * ∑ e : E, if ((g e).1 ∈ U ∧ (g e).2 ∈ U) ∧
            P.part (g e).1 ≠ P.part (g e).2 then 1 else 0 := by
      rw [sum_add_distrib, mul_sum]
      congr 1
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> omega

omit [Fintype V] in
theorem across_sum (U : Finset V) (P : Finpartition U) :
    ∑ A ∈ P.parts, (across g U A).card =
      2 * ((inside g U).filter fun e => P.part (g e).1 ≠ P.part (g e).2).card := by
  simp_rw [card_eq_sum_ite, mem_across, mem_filter, mem_inside]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases hU : (g e).1 ∈ U ∧ (g e).2 ∈ U
  · have hb := sum_border_pair P (g e).1 (g e).2
    have hiff : ((g e).1 ∈ U ↔ (g e).2 ∈ U) := iff_of_true hU.1 hU.2
    simp only [hU, hU.1, hU.2, true_and, hiff, not_true_eq_false, ↓reduceIte, zero_add] at hb ⊢
    rw [hb]
    split_ifs <;> omega
  · simp [← and_assoc, hU]

omit [Fintype V] in
theorem border_decomp (h : A ⊆ U) :
    (border g A).card =
      (across g U A).card + (border g U ∩ border g A).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_union, mem_across, mem_inter, mem_border]
    constructor
    · intro hA
      by_cases h1 : (g e).1 ∈ U <;> by_cases h2 : (g e).2 ∈ U
      · exact Or.inl ⟨h1, h2, hA⟩
      · exact Or.inr ⟨by tauto, hA⟩
      · exact Or.inr ⟨by tauto, hA⟩
      · exact (hA ⟨fun ha => (h1 (h ha)).elim, fun ha => (h2 (h ha)).elim⟩).elim
    · rintro (⟨_, _, hA⟩ | ⟨_, hA⟩) <;> exact hA
  · rw [disjoint_left]
    intro e h1 h2
    simp only [mem_across, mem_inter, mem_border] at h1 h2
    exact h2.1 (iff_of_true h1.1 h1.2.1)

omit [Fintype V] in
theorem ports_sum (U : Finset V) (h : A ⊆ U) :
    ∑ v ∈ A, (border g U ∩ border g {v}).card = (border g U ∩ border g A).card := by
  have one_in {x y : V} (hy : y ∉ U) :
      (∑ v ∈ A, if ¬ (x ∈ ({v} : Finset V) ↔ y ∈ ({v} : Finset V)) then 1 else 0) =
        if ¬ (x ∈ A ↔ y ∈ A) then 1 else 0 := by
    have hyA : y ∉ A := fun ha => hy (h ha)
    have hyv : ∀ v ∈ A, y ≠ v := fun v hv eq => hyA (eq ▸ hv)
    have hsum :
        (∑ v ∈ A, if ¬ (x ∈ ({v} : Finset V) ↔ y ∈ ({v} : Finset V)) then 1 else 0) =
          ∑ v ∈ A, if x = v then 1 else 0 :=
      sum_congr rfl fun v hv => by simp [hyv v hv]
    rw [hsum, sum_ite_eq]
    simp [hyA]
  simp_rw [card_eq_sum_ite]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : (g e).1 ∈ U <;> by_cases h2 : (g e).2 ∈ U
  · simp [h1, h2]
  · simpa [h1, h2] using one_in (x := (g e).1) h2
  · simpa [h1, h2, iff_comm] using one_in (x := (g e).2) h1
  · simp [h1, h2]

#print axioms border_sum
#print axioms across_sum
#print axioms border_decomp
#print axioms ports_sum

end
end RailBridge.Uniform

/-!
# Edges between two sets of vertices

The internal cut between two sides is the common part of their full cuts.
The other edges of each full cut go to the exterior.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] in
theorem across_flip : across g U (U \ A) = across g U A := by
  ext e
  simp only [mem_across, mem_sdiff]
  by_cases h : (g e).1 ∈ U <;> by_cases k : (g e).2 ∈ U <;>
    simp [h, k]
  tauto

omit [Fintype V] in
theorem ports_compl (ha : A ⊆ U) :
    (border g U ∩ border g (U \ A)).card =
      (border g U).card - (border g U ∩ border g A).card := by
  have he : border g U ∩ border g (U \ A) = border g U \ border g A := by
    ext e
    simp only [mem_inter, mem_border, mem_sdiff]
    have h1 : (g e).1 ∈ A → (g e).1 ∈ U := fun h => ha h
    have h2 : (g e).2 ∈ A → (g e).2 ∈ U := fun h => ha h
    tauto
  rw [he, ← card_sdiff_add_card_inter (border g U) (border g A)]
  omega

theorem across_full : across g univ A = border g A := by
  ext e
  simp

omit [DecidableEq E] in
theorem univ_border (g : E → V × V) : border g univ = ∅ := by ext; simp

omit [DecidableEq E] in
theorem compl_border (A : Finset V) : border g (univ \ A) = border g A := by
  ext
  simp
  tauto

omit [Fintype V] [DecidableEq E] in
theorem border_off {e : E} (h : e ∈ border g U) : (g e).1 ≠ (g e).2 := by
  intro he
  exact mem_border.mp h (by rw [he])

theorem narrow_join (hg : Wide g) (hu : U ≠ univ) (hs : (border g U).card < 12) :
    Joins g univ U := by
  rw [joins_iff_cut]
  intro A han ha hd
  have hz : (across g U A).card = 0 := by
    rw [card_eq_zero]
    exact eq_empty_iff_forall_not_mem.mpr (fun e he => disjoint_left.mp hd (mem_univ _) he)
  have h₁ := (hg A han (fun h => hu (eq_univ_of_forall fun v => ha.1 (by simp [h])))).1
  have h₂ := (hg (U \ A) (sdiff_nonempty.mpr ha.2)
    (fun h => hu (eq_univ_of_forall fun v => (mem_sdiff.mp (show v ∈ U \ A by rw [h]; simp)).1))).1
  rw [border_decomp ha.1, hz] at h₁
  rw [border_decomp (sdiff_subset : U \ A ⊆ U), across_flip, ports_compl ha.1, hz] at h₂
  omega

theorem component_border {C : Finset V} (hc : C ∈ (clusters g (univ \ D) univ).parts) :
    border g C ⊆ D := by
  have h := (mem_clusters.mp hc).2.2.2
  rw [across_full] at h
  intro e he
  by_contra he'
  exact disjoint_left.mp h (mem_sdiff.mpr ⟨mem_univ _, he'⟩) he


end
end RailBridge.Uniform

/-!
# Component limits for edge cuts

Each proper component has a cut of size six or more.
Each deleted edge contributes at most two to the sum of the cut sizes.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

theorem border_sum_le (D : Finset E) :
    ∑ A ∈ (clusters g (univ \ D) univ).parts, (border g A).card ≤ 2 * D.card := by
  let P := clusters g (univ \ D) univ
  have hsub : ((inside g univ).filter fun e => P.part (g e).1 ≠ P.part (g e).2) ⊆ D := by
    intro e he
    have hne : P.part (g e).1 ≠ P.part (g e).2 := (mem_filter.mp he).2
    have hmem : P.part (g e).1 ∈ P.parts := P.part_mem.mpr (mem_univ _)
    refine component_border hmem (mem_border.mpr ?_)
    intro hiff
    have h2 : (g e).2 ∈ P.part (g e).1 := hiff.mp (P.mem_part_self.mpr (mem_univ _))
    exact hne (P.part_eq_of_mem hmem h2).symm
  rw [border_sum univ P, univ_border, card_empty, zero_add]
  exact Nat.mul_le_mul_left 2 (card_le_card hsub)

private lemma cut_cap (hg : Wide g) (D : Finset E) {T : Finset (Finset V)}
    (hT : T ⊆ (clusters g (univ \ D) univ).parts)
    (hnu : univ ∉ (clusters g (univ \ D) univ).parts) :
    6 * ((clusters g (univ \ D) univ).parts.card - T.card) +
      ∑ A ∈ T, (border g A).card ≤ 2 * D.card := by
  let P := clusters g (univ \ D) univ
  have hsum : ∑ A ∈ P.parts, (border g A).card ≤ 2 * D.card := border_sum_le D
  have hlow : 6 * (P.parts \ T).card ≤ ∑ A ∈ P.parts \ T, (border g A).card := by
    calc
      6 * (P.parts \ T).card = ∑ _ ∈ P.parts \ T, 6 := by simp [mul_comm]
      _ ≤ ∑ A ∈ P.parts \ T, (border g A).card := sum_le_sum fun A hA => by
        have hAp : A ∈ P.parts := (mem_sdiff.mp hA).1
        exact (hg A (P.nonempty_of_mem_parts hAp) fun h => hnu (by rwa [h] at hAp)).1
  have hcard : (P.parts \ T).card = P.parts.card - T.card := card_sdiff hT
  have hsplit : (∑ A ∈ P.parts \ T, (border g A).card) + ∑ A ∈ T, (border g A).card =
      ∑ A ∈ P.parts, (border g A).card := sum_sdiff hT
  change 6 * (P.parts.card - T.card) + ∑ A ∈ T, (border g A).card ≤ 2 * D.card
  omega

theorem comp_cap (hg : Wide g) (D : Finset E) :
    (clusters g (univ \ D) univ).parts.card ≤ max 1 (D.card / 3) := by
  let P := clusters g (univ \ D) univ
  by_cases h1 : P.parts.card ≤ 1
  · exact le_trans h1 (le_max_left _ _)
  · have hnu : univ ∉ P.parts := fun huniv => by
      have hle : P.parts.card ≤ 1 := card_le_one.mpr fun B hB C hC => by
        obtain ⟨b, hb⟩ := P.nonempty_of_mem_parts hB
        obtain ⟨c, hc⟩ := P.nonempty_of_mem_parts hC
        rw [P.eq_of_mem_parts hB huniv hb (mem_univ b),
          P.eq_of_mem_parts hC huniv hc (mem_univ c)]
      omega
    have hcap : 6 * P.parts.card ≤ 2 * D.card := by
      simpa using cut_cap hg D (empty_subset _) hnu
    exact le_trans (by omega : P.parts.card ≤ D.card / 3) (le_max_right _ _)

theorem border_cap (hg : Wide g) (hn : U.Nonempty) (hu : U ≠ univ)
    (hj : Joins g univ U) :
    (clusters g (univ \ border g U) univ).parts.card ≤ 1 + (border g U).card / 6 := by
  let P := clusters g (univ \ border g U) univ
  have hU : U ∈ P.parts := by
    refine mem_clusters.mpr ⟨hn, subset_univ U, ?_, ?_⟩
    · intro v hv u hu' f hf
      refine hj v hv u hu' f fun e he => hf e ?_
      have hins : e ∈ inside g U := (mem_inter.mp he).2
      have h12 := mem_inside.mp hins
      exact mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _, fun hb => mem_border.mp hb (iff_of_true h12.1 h12.2)⟩, hins⟩
    · rw [across_full]
      exact sdiff_disjoint
  have hnu : univ ∉ P.parts := fun huniv => by
    obtain ⟨v, hv⟩ := hn
    exact hu (P.eq_of_mem_parts hU huniv hv (mem_univ v))
  have hcap := cut_cap hg (border g U) (singleton_subset_iff.mpr hU) hnu
  simp only [card_singleton, sum_singleton] at hcap
  omega

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.comp_cap
#print axioms RailBridge.Uniform.border_cap
