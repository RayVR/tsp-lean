import UniformCycleBound
import RootCycleBound

/-!
# Void law and excess

Two weight functions with `VoidLaw` give the same mass to each subset of nonloop edges.
Loops do not change the components of a graph.
Thus the two weight functions give the same `excess`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] [DecidableEq E] in
private def nonloops (g : E → V × V) : Finset E :=
  univ.filter fun e => (g e).1 ≠ (g e).2

omit [Fintype V] [DecidableEq V] in
private lemma mass_insert_add (w : Finset E → ℝ) (e : E) (S T : Finset E) :
    mass w (fun X => insert e S ⊆ X ∧ Disjoint X T) +
      mass w (fun X => S ⊆ X ∧ Disjoint X (insert e T)) =
    mass w (fun X => S ⊆ X ∧ Disjoint X T) := by
  classical
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  by_cases he : e ∈ X <;> simp [insert_subset_iff, disjoint_insert_right, he]

/-- Each pattern on the specified edges has the same probability if their removal preserves connectivity. -/
theorem mass_free_pattern [Nonempty V] (hw : VoidLaw g w)
    (hc : Joins g (univ \ D) univ) (hl : ∀ e ∈ D, (g e).1 ≠ (g e).2)
    {S : Finset E} (hs : S ⊆ D) :
    mass w (fun X => X ∩ D = S) = 1 / 2 ^ D.card := by
  have hm (U T : Finset E) (hd : Disjoint U T) (h : U ∪ T ⊆ D) :
      mass w (fun X => U ⊆ X ∧ Disjoint X T) = 1 / 2 ^ (U.card + T.card) := by
    induction U using Finset.induction_on generalizing T with
    | empty =>
      rw [empty_union] at h
      simp only [empty_subset, true_and, card_empty, zero_add]
      rw [hw.2.2 T (fun e he => hl e (h he)),
        (joins_iff univ_nonempty).mp (joins_mono hc (sdiff_subset_sdiff Subset.rfl h)), pow_add]
      ring
    | @insert e U he ih =>
      obtain ⟨heT, hd⟩ := disjoint_insert_left.mp hd
      have ht : U ∪ insert e T ⊆ D := by rwa [union_insert, ← insert_union]
      have h₁ := ih T hd ((union_subset_union_right (subset_insert e T)).trans ht)
      have h₂ := ih _ (disjoint_insert_right.mpr ⟨he, hd⟩) ht
      have hadd := mass_insert_add w e U T
      rw [card_insert_of_not_mem heT, ← add_assoc, pow_succ, ← div_div] at h₂
      rw [card_insert_of_not_mem he, Nat.add_right_comm, pow_succ, ← div_div]
      linarith only [h₁, h₂, hadd]
  have hh : (fun X : Finset E => X ∩ D = S) =
      (fun X => S ⊆ X ∧ Disjoint X (D \ S)) := by
    ext X
    constructor
    · rintro rfl
      exact ⟨inter_subset_left, disjoint_left.mpr fun e he hd =>
        (mem_sdiff.mp hd).2 (mem_inter.mpr ⟨he, (mem_sdiff.mp hd).1⟩)⟩
    · rintro ⟨hu,hd⟩
      refine Subset.antisymm (fun e he => ?_) (subset_inter hu hs)
      exact by_contra fun h => disjoint_left.mp hd (mem_inter.mp he).1
        (mem_sdiff.mpr ⟨(mem_inter.mp he).2,h⟩)
  rw [hh, hm _ _ disjoint_sdiff_self_right (union_subset hs sdiff_subset),
    card_sdiff hs, Nat.add_sub_of_le (card_le_card hs)]

#print axioms mass_free_pattern

private lemma mass_sub_disj_eq {w' : Finset E → ℝ}
    (hw : VoidLaw g w) (hw' : VoidLaw g w')
    {S T : Finset E} (hS : S ⊆ nonloops g) (hT : T ⊆ nonloops g) :
    mass w (fun X => S ⊆ X ∧ Disjoint X T) =
      mass w' (fun X => S ⊆ X ∧ Disjoint X T) := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    have hD : ∀ e ∈ T, (g e).1 ≠ (g e).2 := fun e he => (mem_filter.mp (hT he)).2
    have h1 : (fun X : Finset E => (∅ : Finset E) ⊆ X ∧ Disjoint X T) =
        (fun X => Disjoint X T) := by
      ext X
      simp
    rw [h1, hw.2.2 T hD, hw'.2.2 T hD]
  | @insert e S _ ih =>
    have he : e ∈ nonloops g := hS (mem_insert_self e S)
    have hS' : S ⊆ nonloops g := Subset.trans (subset_insert e S) hS
    have hT' : insert e T ⊆ nonloops g := insert_subset he hT
    have hA := ih hS' hT
    have hB := ih hS' hT'
    have hsum := mass_insert_add w e S T
    have hsum' := mass_insert_add w' e S T
    linarith

private lemma mass_inter_eq {w' : Finset E → ℝ}
    (hw : VoidLaw g w) (hw' : VoidLaw g w') (S : Finset E) :
    mass w (fun X => X ∩ nonloops g = S) =
      mass w' (fun X => X ∩ nonloops g = S) := by
  by_cases hS : S ⊆ nonloops g
  · have hpred : (fun X : Finset E => X ∩ nonloops g = S) =
        (fun X => S ⊆ X ∧ Disjoint X (nonloops g \ S)) := by
      ext X
      constructor
      · rintro rfl
        refine ⟨inter_subset_left, disjoint_left.mpr fun e heX heS => ?_⟩
        exact (mem_sdiff.mp heS).2 (mem_inter.mpr ⟨heX, (mem_sdiff.mp heS).1⟩)
      · rintro ⟨hSX, hdisj⟩
        ext e
        simp only [mem_inter]
        constructor
        · rintro ⟨heX, heM⟩
          by_contra heS
          exact disjoint_left.mp hdisj heX (mem_sdiff.mpr ⟨heM, heS⟩)
        · intro heS
          exact ⟨hSX heS, hS heS⟩
    rw [hpred]
    exact mass_sub_disj_eq hw hw' hS sdiff_subset
  · have hpred : ∀ X : Finset E, X ∩ nonloops g ≠ S := fun X hX =>
      hS (hX ▸ inter_subset_right)
    unfold mass
    simp [hpred]

omit [Fintype V] in
private lemma clusters_parts_inter_nonloops (g : E → V × V) (X : Finset E) (U : Finset V) :
    (clusters g X U).parts = (clusters g (X ∩ nonloops g) U).parts := by
  have hpaths : ∀ u v, (paths g X U).r u v ↔ (paths g (X ∩ nonloops g) U).r u v := by
    intro u v
    constructor
    · intro h f hf
      refine h f fun e he => ?_
      by_cases hloop : (g e).1 = (g e).2
      · rw [hloop]
      · obtain ⟨heX, heU⟩ := mem_inter.mp he
        exact hf e (mem_inter.mpr ⟨mem_inter.mpr ⟨heX, mem_filter.mpr ⟨mem_univ e, hloop⟩⟩, heU⟩)
    · intro h f hf
      exact h f fun e he =>
        hf e (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp he).1).1, (mem_inter.mp he).2⟩)
  have hpart : ∀ v, (clusters g X U).part v = (clusters g (X ∩ nonloops g) U).part v := by
    intro v
    ext u
    simp only [mem_part, hpaths]
  ext B
  constructor <;> intro hB
  · obtain ⟨v, hv⟩ := (clusters g X U).nonempty_of_mem_parts hB
    have hvU := (clusters g X U).le hB hv
    rw [← (clusters g X U).part_eq_of_mem hB hv, hpart v]
    exact (clusters g (X ∩ nonloops g) U).part_mem.mpr hvU
  · obtain ⟨v, hv⟩ := (clusters g (X ∩ nonloops g) U).nonempty_of_mem_parts hB
    have hvU := (clusters g (X ∩ nonloops g) U).le hB hv
    rw [← (clusters g (X ∩ nonloops g) U).part_eq_of_mem hB hv, ← hpart v]
    exact (clusters g X U).part_mem.mpr hvU

omit [Fintype V] in
private lemma excess_eq_sum_mass (g : E → V × V) (w : Finset E → ℝ) (U : Finset V) :
    excess g w U =
      ∑ S : Finset E, mass w (fun X => X ∩ nonloops g = S) *
        (((clusters g S U).parts.card : ℝ) - 1) := by
  classical
  unfold excess
  rw [← Finset.sum_fiberwise (univ : Finset (Finset E)) (fun X => X ∩ nonloops g)]
  refine sum_congr rfl fun S _ => ?_
  trans (∑ X ∈ univ.filter (fun X => X ∩ nonloops g = S), w X) *
      (((clusters g S U).parts.card : ℝ) - 1)
  · rw [sum_mul]
    refine sum_congr rfl fun X hX => ?_
    have hXS : X ∩ nonloops g = S := (mem_filter.mp hX).2
    rw [clusters_parts_inter_nonloops g X U, hXS]
  · congr 1
    unfold mass
    rw [sum_filter]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : X ∩ nonloops g = S <;> simp [h]

theorem excess_eq_of_void {w' : Finset E → ℝ}
    (hw : VoidLaw g w) (hw' : VoidLaw g w') :
    excess g w univ = excess g w' univ := by
  rw [excess_eq_sum_mass, excess_eq_sum_mass]
  refine sum_congr rfl fun S _ => ?_
  rw [mass_inter_eq hw hw' S]

theorem void_join [Nonempty V] (hw : VoidLaw g w) : Joins g univ univ := by
  have h := hw.2.2 ∅ (by simp)
  have h0 : mass w (fun X => Disjoint X ∅) = 1 := by simpa [mass] using hw.2.1
  rw [h0, sdiff_empty, card_empty, zero_add, eq_div_iff (by positivity), one_mul] at h
  exact (joins_iff univ_nonempty).mpr
    ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h.symm)

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.excess_eq_of_void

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
    (he : ∀ e ∈ D, π (g e).1 = π (g e).2) :
    ∑ X : Finset E, w X * (((clusters g (X ∪ D) univ).parts.card : ℝ) - 1) ≤
      excess (fun e => (π (g e).1, π (g e).2))
        (cycleWeight (fun e => (π (g e).1, π (g e).2))) univ := by
  have hp := project_void hs hw hf he
  rw [← excess_eq_of_void hp (cycle_law (void_join hp))]
  unfold excess
  refine sum_le_sum fun X _ => ?_
  have hj : ∀ u v, π u = π v → (paths g (X ∪ D) univ).r u v := by
    intro u v h f hF
    refine hf u v h f fun e hD => hF e ?_
    exact mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hD).1,(mem_inter.mp hD).2⟩
  rw [clusters_fold_eq hs hj]
  apply mul_le_mul_of_nonneg_left _ (hw.1 X)
  exact sub_le_sub_right (Nat.cast_le.mpr (clusters_mono subset_union_left)) _

theorem free_fibres (g : E → V × V) (D : Finset E) :
    let π : V → ↥(clusters g D univ).parts := fun v => ⟨(clusters g D univ).part v,
      (clusters g D univ).part_mem.mpr (mem_univ _)⟩
    Function.Surjective π ∧
      (∀ u v, π u = π v ↔ (paths g D univ).r u v) ∧
      ∀ e ∈ D, π (g e).1 = π (g e).2 := by
  intro π
  let P := clusters g D univ
  have hp : ∀ u v, π u = π v ↔ (paths g D univ).r u v := by
    intro u v
    rw [Subtype.ext_iff]
    change P.part u = P.part v ↔ _
    rw [eq_comm, ← P.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u)]
    simp only [P, mem_part, mem_univ, true_and]
  refine ⟨?_, hp, fun e he => (hp _ _).mpr fun f hf =>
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
    have hsum : ∑ C ∈ P.parts, (border g C).card ≤ 2 * (univ \ D).card := by
      simpa [show univ \ (univ \ D) = D by ext; simp] using border_sum_le (g := g) (univ \ D)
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
      (((clusters g D univ).parts.card : ℝ) - 1) / 8 := by
  let π : V → ↥(clusters g D univ).parts := fun v => ⟨(clusters g D univ).part v,
    (clusters g D univ).part_mem.mpr (mem_univ _)⟩
  obtain ⟨hs,hf,he⟩ := free_fibres g D
  haveI := Nonempty.map π (inferInstance : Nonempty V)
  have hg := quotient_wide hs hc (fun v => by
    obtain ⟨u,hne,hp⟩ := hx v
    exact ⟨u,hne,(hf v u).mpr hp⟩)
  refine (projected_excess hs hw (fun v u h => (hf v u).mp h) he).trans ?_
  simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using mincut_average (m := 3) hg

theorem free_labels (hw : VoidLaw g w)
    (hc : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card)
    (hx : ∀ v, ∃ e, e ∉ P ∧ ((g e).1 = v ∨ (g e).2 = v) ∧ (g e).1 ≠ (g e).2)
    (f : Finset E → V → V)
    (hf : ∀ X e, e ∈ X ∨ e ∉ P → f X (g e).1 = f X (g e).2) :
    (∑ X : Finset E, w X * (((univ.image (f X)).card - 1 : ℕ) : ℝ)) ≤ (P.card:ℝ) / 24 := by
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
