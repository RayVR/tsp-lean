import UniformCycleBound

/-!
# The components forced by free edges

Contract the components of a fixed edge set.
The measure on the quotient satisfies the same formula for empty edge sets.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

theorem projected_excess {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    {π : V → W} (hs : Function.Surjective π) (hw : VoidLaw g w)
    (hf : ∀ u v, π u = π v → (paths g D univ).r u v)
    (he : ∀ e ∈ D, π (g e).1 = π (g e).2)
    (hg : Wide (fun e => (π (g e).1, π (g e).2))) :
    ∑ X : Finset E, w X * (((clusters g (X ∪ D) univ).parts.card : ℝ) - 1) ≤
      ((Fintype.card W : ℝ) - 1) / 6 := by
  let G : E → W × W := fun e => (π (g e).1, π (g e).2)
  refine le_trans (b := excess G w univ) ?_ (wide_excess hg (project_void hs hw hf he))
  refine sum_le_sum fun X _ => ?_
  have hj : ∀ u v, π u = π v → (paths g (X ∪ D) univ).r u v := by
    intro u v h f hF
    refine hf u v h f fun e hD => hF e ?_
    exact mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hD).1,(mem_inter.mp hD).2⟩
  rw [clusters_fold_eq hs hj]
  apply mul_le_mul_of_nonneg_left _ (hw.1 X)
  exact sub_le_sub_right (Nat.cast_le.mpr (clusters_mono subset_union_left)) _

theorem free_fibres (g : E → V × V) (D : Finset E) :
    ∃ π : V → ↥(clusters g D univ).parts, Function.Surjective π ∧
      (∀ u v, π u = π v ↔ (paths g D univ).r u v) ∧
      ∀ e ∈ D, π (g e).1 = π (g e).2 := by
  let P := clusters g D univ
  let π : V → ↥P.parts := fun v => ⟨P.part v, P.part_mem.mpr (mem_univ _)⟩
  have hp : ∀ u v, π u = π v ↔ (paths g D univ).r u v := by
    intro u v
    rw [Subtype.ext_iff]
    change P.part u = P.part v ↔ _
    rw [eq_comm, ← P.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u)]
    simp only [P, mem_part, mem_univ, true_and]
  refine ⟨π, ?_, hp, fun e he => (hp _ _).mpr fun f hf =>
    hf e (mem_inter.mpr ⟨he,mem_inside.mpr ⟨mem_univ _,mem_univ _⟩⟩)⟩
  rintro ⟨C,hc⟩
  obtain ⟨v,hv⟩ := P.nonempty_of_mem_parts hc
  exact ⟨v, Subtype.ext (P.part_eq_of_mem hc hv)⟩


end
end RailBridge.Uniform

/-!
# Quotient cuts and part limits

A cut in the quotient has the same edges as its preimage.
Each part has two or more vertices. Thus each proper cut in the quotient has a nontrivial preimage.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [DecidableEq E] in
theorem quotient_wide {W : Type} [Fintype W] [DecidableEq W]
    {π : V → W} (hs : Function.Surjective π)
    (hc : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card)
    (hx : ∀ v, ∃ u, v ≠ u ∧ π v = π u) :
    Wide (fun e => (π (g e).1, π (g e).2)) := by
  intro B hBne hBnu
  let A : Finset V := univ.filter fun v => π v ∈ B
  have hborder : border (fun e => (π (g e).1, π (g e).2)) B = border g A := by
    ext e
    simp [A]
  have htwo : ∀ S : Finset V, (∃ v, ∀ u, π v = π u → u ∈ S) → 2 ≤ S.card := by
    rintro S ⟨v, hv⟩
    obtain ⟨u, hvu, hπ⟩ := hx v
    exact one_lt_card.mpr ⟨v, hv v rfl, u, hv u hπ, hvu⟩
  have hA : 2 ≤ A.card := by
    obtain ⟨w, hw⟩ := hBne
    obtain ⟨v, rfl⟩ := hs w
    exact htwo A ⟨v, fun u hπ => mem_filter.mpr ⟨mem_univ u, hπ ▸ hw⟩⟩
  have hAc : 2 ≤ (univ \ A).card := by
    have hex : ∃ w, w ∉ B := by
      by_contra h
      push_neg at h
      exact hBnu (eq_univ_of_forall h)
    obtain ⟨w, hw⟩ := hex
    obtain ⟨v, rfl⟩ := hs w
    exact htwo (univ \ A) ⟨v, fun u hπ => mem_sdiff.mpr ⟨mem_univ u, fun hu =>
      hw (hπ ▸ (mem_filter.mp hu).2)⟩⟩
  rw [hborder]
  exact hc A hA hAc

theorem parts_budget (D : Finset E)
    (hc : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card)
    (hx : ∀ v, ∃ u, v ≠ u ∧ (paths g D univ).r v u) :
    3 * ((clusters g D univ).parts.card - 1) ≤ (univ \ D).card := by
  let P := clusters g D univ
  change 3 * (P.parts.card - 1) ≤ (univ \ D).card
  by_cases h1 : P.parts.card ≤ 1
  · omega
  · have htwo : ∀ C ∈ P.parts, 2 ≤ C.card := fun C hC => by
      obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hC
      obtain ⟨u, hvu, hrel⟩ := hx v
      have hu : u ∈ C := by
        rw [← P.part_eq_of_mem hC hv]
        exact mem_part.mpr ⟨mem_univ v, mem_univ u, hrel⟩
      exact one_lt_card.mpr ⟨v, hv, u, hu, hvu⟩
    have hD : univ \ (univ \ D) = D := by
      ext e
      simp
    have hsub : ((inside g univ).filter fun e => P.part (g e).1 ≠ P.part (g e).2) ⊆ univ \ D := by
      intro e he
      have hne : P.part (g e).1 ≠ P.part (g e).2 := (mem_filter.mp he).2
      have hmem : P.part (g e).1 ∈ P.parts := P.part_mem.mpr (mem_univ _)
      have hmem' : P.part (g e).1 ∈ (clusters g (univ \ (univ \ D)) univ).parts := by
        rwa [hD]
      refine component_border hmem' (mem_border.mpr ?_)
      intro hiff
      have h2 : (g e).2 ∈ P.part (g e).1 := hiff.mp (P.mem_part_self.mpr (mem_univ _))
      exact hne (P.part_eq_of_mem hmem h2).symm
    have hsum : ∑ C ∈ P.parts, (border g C).card ≤ 2 * (univ \ D).card := by
      rw [border_sum univ P, univ_border, card_empty, zero_add]
      exact Nat.mul_le_mul_left 2 (card_le_card hsub)
    have hlow : 6 * P.parts.card ≤ ∑ C ∈ P.parts, (border g C).card := by
      calc
        6 * P.parts.card = ∑ _ ∈ P.parts, 6 := by simp [mul_comm]
        _ ≤ ∑ C ∈ P.parts, (border g C).card := sum_le_sum fun C hC => by
          obtain ⟨B, hB, hBC⟩ := exists_mem_ne (by omega : 1 < P.parts.card) C
          have hBsub : B ⊆ univ \ C := fun b hb =>
            mem_sdiff.mpr ⟨mem_univ b, fun hbC => hBC (P.eq_of_mem_parts hB hC hb hbC)⟩
          exact (hc C (htwo C hC) (le_trans (htwo B hB) (card_le_card hBsub))).1
    omega

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.quotient_wide
#print axioms RailBridge.Uniform.parts_budget

/-!
# Label bound

A map that is constant on the edges of `X` has one value on each component.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private lemma label_eq_of_paths {f : V → V}
    (hf : ∀ e ∈ X, f (g e).1 = f (g e).2)
    {v u : V} (hr : (paths g X univ).r v u) :
    f v = f u := by
  have hb := hr (fun x => decide (f x = f u)) fun e he => by
    simp [hf e (mem_inter.mp he).1]
  simpa using hb

theorem label_bound [Nonempty V] (f : V → V)
    (hf : ∀ e ∈ X, f (g e).1 = f (g e).2) :
    ((((univ.image f).card - 1 : ℕ)) : ℝ) ≤
      ((clusters g X univ).parts.card : ℝ) - 1 := by
  let φ : Finset V → V := fun B =>
    if h : B.Nonempty then f h.choose else Classical.arbitrary V
  have hsub : univ.image f ⊆ (clusters g X univ).parts.image φ := by
    intro y hy
    obtain ⟨v, -, rfl⟩ := mem_image.mp hy
    have hmem : (clusters g X univ).part v ∈ (clusters g X univ).parts :=
      (clusters g X univ).part_mem.mpr (mem_univ v)
    have hne : ((clusters g X univ).part v).Nonempty :=
      (clusters g X univ).nonempty_of_mem_parts hmem
    refine mem_image.mpr ⟨(clusters g X univ).part v, hmem, ?_⟩
    simp only [φ, dif_pos hne]
    exact (label_eq_of_paths hf (mem_part.mp hne.choose_spec).2.2).symm
  have hcard : (univ.image f).card ≤ (clusters g X univ).parts.card :=
    (card_le_card hsub).trans card_image_le
  have hpos : 1 ≤ (univ.image f).card := card_pos.mpr (univ_nonempty.image f)
  rw [Nat.cast_sub hpos, Nat.cast_one]
  exact sub_le_sub_right (by exact_mod_cast hcard) 1

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.label_bound

/-!
# Partition tests with no singleton parts

Free edges cover each vertex. Each proper cut in the quotient has six or more edges.
One estimate uses the number of parts. The other uses the number of priced edges.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

variable [Nonempty V] {P : Finset E}

theorem free_rank (hw : VoidLaw g w)
    (hc : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card)
    (hx : ∀ v, ∃ u, v ≠ u ∧ (paths g D univ).r v u) :
    ∑ X : Finset E, w X * (((clusters g (X ∪ D) univ).parts.card : ℝ) - 1) ≤
      (((clusters g D univ).parts.card : ℝ) - 1) / 6 := by
  obtain ⟨π,hs,hf,he⟩ := free_fibres g D
  haveI := Nonempty.map π (inferInstance : Nonempty V)
  have hg := quotient_wide hs hc (fun v => by
    obtain ⟨u,hne,hp⟩ := hx v
    exact ⟨u,hne,(hf v u).mpr hp⟩)
  simpa using projected_excess hs hw (fun v u h => (hf v u).mp h) he hg

theorem free_labels (hw : VoidLaw g w)
    (hc : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card)
    (hx : ∀ v, ∃ e, e ∉ P ∧ ((g e).1 = v ∨ (g e).2 = v) ∧ (g e).1 ≠ (g e).2)
    (f : Finset E → V → V)
    (hf : ∀ X e, e ∈ X ∨ e ∉ P → f X (g e).1 = f X (g e).2) :
    (∑ X : Finset E, w X * (((univ.image (f X)).card - 1 : ℕ) : ℝ)) ≤ (P.card:ℝ) / 18 := by
  let D : Finset E := univ \ P
  have hpart (v : V) : ∃ u, v ≠ u ∧ (paths g D univ).r v u := by
    obtain ⟨e,he,hv,hne⟩ := hx v
    have hp : (paths g D univ).r (g e).1 (g e).2 := fun _ h =>
      h e (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,he⟩,by simp⟩)
    rcases hv with rfl | rfl
    · exact ⟨_,hne,hp⟩
    · exact ⟨_,hne.symm,(paths g D univ).symm hp⟩
  refine le_trans ?_ ((free_rank hw hc hpart).trans ?_)
  · refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (label_bound _ ?_) (hw.1 X)
    intro e he
    apply hf
    exact (mem_union.mp he).imp_right fun h => (mem_sdiff.mp h).2
  have hb := parts_budget D hc hpart
  have hP : univ \ D = P := by ext; simp [D]
  rw [hP] at hb
  have hnat : 3 * (clusters g D univ).parts.card ≤ P.card + 3 := by omega
  have hr : 3 * ((clusters g D univ).parts.card : ℝ) ≤ (P.card : ℝ) + 3 := by
    exact_mod_cast hnat
  linarith


end
end RailBridge.Uniform
