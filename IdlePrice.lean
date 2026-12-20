import SingletonParity
import DiamondTours

/-!
# Dense parts in a price test

For a set of free edges, compare the mean number of components with the price allowance.
Select a maximizer of minimum size.
Removal of a nonempty subset of its edges must decrease the difference.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}
variable {A : Finset V} {w : Finset E → ℝ}

/-- The excess in units of one priced edge. -/
def priceExcess (g : E → V × V) (w : Finset E → ℝ) (D : Finset E) : ℝ :=
  12 * (∑ X, w X * (((clusters g (X ∪ D) univ).parts.card : ℝ) - 1)) -
    (↑(univ \ D).card : ℝ)

theorem least_maximum (g : E → V × V) (w : Finset E → ℝ) :
    ∃ D, (∀ S, priceExcess g w S ≤ priceExcess g w D) ∧
      ∀ S ⊂ D, priceExcess g w S < priceExcess g w D := by
  obtain ⟨T, _, ht⟩ := exists_max_image univ (priceExcess g w) univ_nonempty
  let M := univ.filter fun S => priceExcess g w S = priceExcess g w T
  obtain ⟨D, hD, hd⟩ := exists_min_image M card ⟨T, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have eq := (mem_filter.mp hD).2
  refine ⟨D, fun S => eq.symm ▸ ht S (mem_univ S), fun S hs => ?_⟩
  rw [eq]
  exact lt_of_le_of_ne (ht S (mem_univ _)) fun he =>
    not_le_of_gt (card_lt_card hs) (hd S (mem_filter.mpr ⟨mem_univ _, he⟩))

omit [Fintype V] in
theorem idle_average
    (hs : ∀ v : V, mass w (fun X => Disjoint X (border g {v})) = 1 / 8) (U : Finset V) :
    ∑ X, w X * ((U.filter fun v => Disjoint X (border g {v})).card : ℝ) = U.card / 8 := by
  classical
  calc
    _ = ∑ v ∈ U, mass w (fun X => Disjoint X (border g {v})) := by
      simp only [mass]
      rw [sum_comm (s := U)]
      refine sum_congr rfl fun X _ => ?_
      rw [← sum_boole, mul_sum]
      apply sum_congr rfl
      intro v _
      by_cases h : Disjoint X (border g {v}) <;> simp [h]
    _ = _ := by simp [hs, div_eq_mul_inv]

theorem idle_refinement_cost {F : Finset E}
    (hw : VoidLaw g w)
    (hs : ∀ v : V, mass w (fun X => Disjoint X (border g {v})) = 1 / 8)
    (hf : F ⊆ D)
    (hg : ∀ X : Finset E,
      let J := U.filter fun v => Disjoint X (border g {v})
      (clusters g (X ∪ D) univ).parts.card + J.card ≤
        (clusters g (X ∪ (D \ F)) univ).parts.card + (if J = A then 1 else 0)) :
    priceExcess g w D + (3 / 2 : ℝ) * U.card ≤
      priceExcess g w (D \ F) + F.card +
        12 * mass w (fun X => (U.filter fun v => Disjoint X (border g {v})) = A) := by
  classical
  have hsums :
      (∑ X, w X * (((clusters g (X ∪ D) univ).parts.card : ℝ) - 1)) +
        (∑ X, w X * ((U.filter fun v => Disjoint X (border g {v})).card : ℝ)) ≤
      (∑ X, w X * (((clusters g (X ∪ (D \ F)) univ).parts.card : ℝ) - 1)) +
        mass w (fun X => (U.filter fun v => Disjoint X (border g {v})) = A) := by
    unfold mass
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    let J := U.filter fun v => Disjoint X (border g {v})
    have h : ((clusters g (X ∪ D) univ).parts.card : ℝ) + J.card ≤
        ((clusters g (X ∪ (D \ F)) univ).parts.card : ℝ) + (if J = A then 1 else 0) := by
      exact_mod_cast hg X
    have hm := mul_le_mul_of_nonneg_left h (hw.1 X)
    by_cases hJA : J = A
    · dsimp only [J] at hJA hm
      simp only [if_pos hJA] at hm ⊢
      linarith only [hm]
    · dsimp only [J] at hJA hm
      simp only [if_neg hJA] at hm ⊢
      linarith only [hm]
  rw [idle_average hs] at hsums
  have hcard : ((univ \ (D \ F)).card : ℝ) = ((univ \ D).card : ℝ) + F.card := by
    exact_mod_cast (show (univ \ (D \ F)).card = (univ \ D).card + F.card by
      rw [card_sdiff (subset_univ _), card_sdiff (subset_univ D),
        card_sdiff hf]
      have := card_le_card hf
      have := card_le_card (subset_univ D)
      omega)
  unfold priceExcess
  linarith only [hcard, hsums]

/-- Specify zeros on the first star and two other edges. -/
theorem idle_pair_cost [Nonempty V] (hj : Joins g univ univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ (univ \ S).card → 6 ≤ (border g S).card)
    (hn : 4 ≤ Fintype.card V) {u v : V} (hu : u ≠ v) :
    mass (cycleWeight g) (fun X => Disjoint X (border g {u} ∪ border g {v})) ≤ 1 / 32 := by
  let B := border g {v} \ border g {u}
  have h6' : 6 ≤ (border g {u,v}).card := h6 _ (card_pair hu).ge (by
    rw [card_sdiff (subset_univ _), card_univ, card_pair hu]
    omega)
  have hsub : border g {u,v} ⊆ border g {u} ∪ B := by
    intro e he
    simp only [B, mem_union, mem_sdiff, mem_border, mem_singleton, mem_insert] at he ⊢
    tauto
  have hB := h6'.trans ((card_le_card hsub).trans (card_union_le _ _))
  rw [h4] at hB
  obtain ⟨T,ht,ht2⟩ := exists_subset_card_eq (show 2 ≤ B.card by omega)
  have hT : T ⊆ border g {v} := Subset.trans ht sdiff_subset
  have hd : Disjoint (border g {u}) T := disjoint_left.mpr fun e h h' =>
    (mem_sdiff.mp (ht h')).2 h
  have hw := cycle_law hj
  refine le_trans (mass_le (Q := fun X => Disjoint X (border g {u} ∪ T)) hw.1
      fun _ he => he.mono_right (union_subset_union (Subset.refl _) hT)) ?_
  have hnl : ∀ e ∈ border g {u} ∪ T, (g e).1 ≠ (g e).2 := fun _ he =>
    (mem_union.mp he).elim border_off (fun h => border_off (hT h))
  rw [hw.2.2 _ hnl, star_deletion h4 h6 hn u T ht2.le,
    card_union_of_disjoint hd, h4, ht2]
  norm_num

/-!
# Isolation refinement

Remove the edges of `D` in `A` that have an endpoint in `U`.
Each vertex in `U` with no edge in `X` becomes a singleton part.
A vertex that is not in `J` gives a different part in the refinement.
-/

private lemma paths_mono {E₁ E₂ : Finset E} (h : E₁ ⊆ E₂) {u v : V}
    (hr : (paths g E₁ univ).r u v) :
    (paths g E₂ univ).r u v :=
  fun f hf => hr f fun e he =>
    hf e (mem_inter.mpr ⟨h (mem_inter.mp he).1, (mem_inter.mp he).2⟩)

private lemma part_subset_of_subset {E₁ E₂ : Finset E} (h : E₁ ⊆ E₂) (v : V) :
    (clusters g E₁ univ).part v ⊆ (clusters g E₂ univ).part v := by
  intro u hu
  rw [mem_part] at hu ⊢
  exact ⟨hu.1, hu.2.1, paths_mono h hu.2.2⟩

private lemma singleton_mem_refined {A : Finset V} (hA : A ∈ (clusters g D univ).parts)
    (hU : U ⊆ A) (X : Finset E) {v : V}
    (hvU : v ∈ U) (hvX : Disjoint X (border g {v})) :
    {v} ∈ (clusters g (X ∪ (D \ (D ∩ (inside g A \ inside g (A \ U))))) univ).parts := by
  rw [mem_clusters]
  refine ⟨singleton_nonempty v, subset_univ _, ?_, ?_⟩
  · intro x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
  · rw [disjoint_left]
    intro e heE heAc
    have heB : e ∈ border g {v} := (mem_inter.mp heAc).2
    rcases mem_union.mp heE with heX | heDF
    · exact disjoint_left.mp hvX heX heB
    · obtain ⟨heD, heF⟩ := mem_sdiff.mp heDF
      apply heF
      refine mem_inter.mpr ⟨heD, mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · have hdisjA := (mem_clusters.mp hA).2.2.2
        have hnotAc : e ∉ across g univ A := disjoint_left.mp hdisjA heD
        have hiffA : (g e).1 ∈ A ↔ (g e).2 ∈ A :=
          Classical.byContradiction fun hne =>
            hnotAc (mem_across.mpr ⟨mem_univ _, mem_univ _, hne⟩)
        have hneV : ¬ ((g e).1 = v ↔ (g e).2 = v) := by
          simpa [mem_border, mem_singleton] using heB
        have hvA : v ∈ A := hU hvU
        by_cases h1 : (g e).1 = v
        · have h1A : (g e).1 ∈ A := h1 ▸ hvA
          exact mem_inside.mpr ⟨h1A, hiffA.mp h1A⟩
        · have h2 : (g e).2 = v := by tauto
          have h2A : (g e).2 ∈ A := h2 ▸ hvA
          exact mem_inside.mpr ⟨hiffA.mpr h2A, h2A⟩
      · intro hin
        obtain ⟨h1, h2⟩ := mem_inside.mp hin
        have hneV : ¬ ((g e).1 = v ↔ (g e).2 = v) := by
          simpa [mem_border, mem_singleton] using heB
        by_cases h1v : (g e).1 = v
        · exact (mem_sdiff.mp h1).2 (h1v ▸ hvU)
        · have h2v : (g e).2 = v := by tauto
          exact (mem_sdiff.mp h2).2 (h2v ▸ hvU)

theorem isolate_refinement {A : Finset V} (hA : A ∈ (clusters g D univ).parts)
    (hU : U ⊆ A) (X : Finset E) :
    let J := U.filter fun v => Disjoint X (border g {v})
    let F := D ∩ (inside g A \ inside g (A \ U))
    (clusters g (X ∪ D) univ).parts.card + J.card ≤
      (clusters g (X ∪ (D \ F)) univ).parts.card + (if J = A then 1 else 0) := by
  intro J F
  set P := clusters g (X ∪ (D \ F)) univ
  set Q := clusters g (X ∪ D) univ
  set S : Finset (Finset V) := J.image fun v => {v}
  let φ : Finset V → Finset V := fun B => if h : B.Nonempty then Q.part h.choose else ∅
  have hSsub : S ⊆ P.parts := by
    intro B hB
    obtain ⟨v, hvJ, rfl⟩ := mem_image.mp hB
    obtain ⟨hvU, hvX⟩ := mem_filter.mp hvJ
    exact singleton_mem_refined hA hU X hvU hvX
  have hScard : S.card = J.card :=
    card_image_of_injective J singleton_injective
  have hPsplit : (P.parts \ S).card + J.card = P.parts.card := by
    rw [← hScard]
    exact card_sdiff_add_card_eq_card hSsub
  have hmap : ∀ C ∈ Q.parts, (∃ w ∈ C, w ∉ J) → C ∈ (P.parts \ S).image φ := by
    rintro C hC ⟨w, hwC, hwJ⟩
    have hwP : P.part w ∈ P.parts := P.part_mem.mpr (mem_univ w)
    have hwS : P.part w ∉ S := by
      intro hmem
      obtain ⟨v, hvJ, hvEq⟩ := mem_image.mp hmem
      have hww : w ∈ P.part w := P.mem_part_self.mpr (mem_univ w)
      rw [← hvEq, mem_singleton] at hww
      exact hwJ (hww ▸ hvJ)
    refine mem_image.mpr ⟨P.part w, mem_sdiff.mpr ⟨hwP, hwS⟩, ?_⟩
    have hne : (P.part w).Nonempty := P.nonempty_of_mem_parts hwP
    simp only [φ, dif_pos hne]
    have hxQ : hne.choose ∈ Q.part w :=
      part_subset_of_subset (union_subset_union Subset.rfl sdiff_subset) w hne.choose_spec
    rw [Q.part_eq_of_mem hC hwC] at hxQ
    exact Q.part_eq_of_mem hC hxQ
  have hsubJ : ∀ C ∈ Q.parts, C ⊆ J → J = A ∧ C = A := by
    intro C hC hCJ
    obtain ⟨v, hvC⟩ := Q.nonempty_of_mem_parts hC
    have hvJ : v ∈ J := hCJ hvC
    have hvA : v ∈ A := hU (mem_filter.mp hvJ).1
    have hAC : A ⊆ C := by
      rw [← (clusters g D univ).part_eq_of_mem hA hvA, ← Q.part_eq_of_mem hC hvC]
      exact part_subset_of_subset subset_union_right v
    have hJA : J ⊆ A := Subset.trans (filter_subset _ _) hU
    exact ⟨Subset.antisymm hJA (Subset.trans hAC hCJ),
      Subset.antisymm (Subset.trans hCJ hJA) hAC⟩
  by_cases hJA : J = A
  · rw [if_pos hJA]
    have hsub : Q.parts.erase A ⊆ (P.parts \ S).image φ := by
      intro C hC
      have hCA : C ≠ A := ne_of_mem_erase hC
      have hCQ : C ∈ Q.parts := mem_of_mem_erase hC
      have hnot : ¬ C ⊆ J := fun hCJ => hCA (hsubJ C hCQ hCJ).2
      exact hmap C hCQ (not_subset.mp hnot)
    have hle : (Q.parts.erase A).card ≤ (P.parts \ S).card :=
      (card_le_card hsub).trans card_image_le
    have herase : Q.parts.card ≤ (Q.parts.erase A).card + 1 := by
      by_cases hAQ : A ∈ Q.parts
      · rw [card_erase_add_one hAQ]
      · rw [erase_eq_of_not_mem hAQ]
        omega
    omega
  · rw [if_neg hJA, add_zero]
    have hsub : Q.parts ⊆ (P.parts \ S).image φ := by
      intro C hC
      have hnot : ¬ C ⊆ J := fun hCJ => hJA (hsubJ C hC hCJ).1
      exact hmap C hC (not_subset.mp hnot)
    have hle : Q.parts.card ≤ (P.parts \ S).card :=
      (card_le_card hsub).trans card_image_le
    omega

#print axioms RailBridge.Uniform.isolate_refinement

private theorem dense_loss
    (hw : VoidLaw g w)
    (hs : ∀ v : V, mass w (fun X => Disjoint X (border g {v})) = 1 / 8)
    (hp : ∀ B ⊂ D, priceExcess g w B < priceExcess g w D)
    (hA : A ∈ (clusters g D univ).parts)
    (hU : U ⊆ A) (hu : U.Nonempty)
    (hr : mass w (fun X => (U.filter fun v => Disjoint X (border g {v})) = A) ≤ (1 : ℝ) / 32) :
    (3 / 2 : ℝ) * U.card <
      (D ∩ (inside g A \ inside g (A \ U))).card +
        12 * mass w (fun X => (U.filter fun v => Disjoint X (border g {v})) = A) := by
  let F := D ∩ (inside g A \ inside g (A \ U))
  have hf : F ⊆ D := inter_subset_left
  have hb := idle_refinement_cost (A := A) (U := U) hw hs hf (isolate_refinement hA hU)
  have hlt : D \ F ⊂ D := by
    refine ⟨sdiff_subset, ?_⟩
    intro h
    have he : D \ F = D := Subset.antisymm sdiff_subset h
    have hz : F.card = 0 := by
      have hsum := card_sdiff_add_card_eq_card hf
      rw [he] at hsum
      omega
    have hn : (1 : ℝ) ≤ U.card := by exact_mod_cast card_pos.mpr hu
    rw [he, hz, Nat.cast_zero] at hb
    linarith only [hb, hn, hr]
  have hdrop := hp _ hlt
  change _ < (F.card : ℝ) + _
  linarith only [hb, hdrop]

/-- Each proper nonempty subset touches more than three free edges for each two vertices. -/
theorem touches_dense
    (hw : VoidLaw g w)
    (hs : ∀ v : V, mass w (fun X => Disjoint X (border g {v})) = 1 / 8)
    (hp : ∀ B ⊂ D, priceExcess g w B < priceExcess g w D)
    (hA : A ∈ (clusters g D univ).parts)
    (hU : U ⊂ A) (hu : U.Nonempty) :
    3 * U.card < 2 * (D ∩ (inside g A \ inside g (A \ U))).card := by
  have hz : mass w (fun X => (U.filter fun v => Disjoint X (border g {v})) = A) = 0 := by
    unfold mass
    apply sum_eq_zero
    intro X _
    refine if_neg fun he => hU.2 ?_
    rw [← he]
    exact filter_subset _ _
  have h := dense_loss hw hs hp hA hU.1 hu (hz.le.trans (by norm_num))
  rw [hz] at h
  exact_mod_cast (show (3 : ℝ) * U.card <
    2 * (D ∩ (inside g A \ inside g (A \ U))).card by linarith only [h])

theorem whole_dense
    (hw : VoidLaw g w)
    (hs : ∀ v : V, mass w (fun X => Disjoint X (border g {v})) = 1 / 8)
    (hp : ∀ B ⊂ D, priceExcess g w B < priceExcess g w D)
    (hA : A ∈ (clusters g D univ).parts)
    (ha : 2 ≤ A.card)
    (hpair : ∀ u v : V, u ≠ v →
      mass w (fun X => Disjoint X (border g {u} ∪ border g {v})) ≤ 1 / 32) :
    3 * A.card ≤ 2 * (D ∩ inside g A).card := by
  obtain ⟨u,hu,v,hv,he⟩ := one_lt_card.mp ha
  have hr : mass w (fun X => (A.filter fun v => Disjoint X (border g {v})) = A) ≤
      (1 : ℝ) / 32 := by
    refine le_trans ?_ (hpair u v he)
    refine mass_le hw.1 fun X hx => ?_
    exact disjoint_union_right.mpr ⟨(mem_filter.mp (hx.symm ▸ hu :
      u ∈ A.filter fun v => Disjoint X (border g {v}))).2,
      (mem_filter.mp (hx.symm ▸ hv : v ∈ A.filter fun v => Disjoint X (border g {v}))).2⟩
  have hl := dense_loss hw hs hp hA Subset.rfl ⟨u,hu⟩ hr
  have hi := card_le_card (show D ∩ (inside g A \ inside g (A \ A)) ⊆
      D ∩ inside g A from inter_subset_inter (Subset.refl _) sdiff_subset)
  by_contra! h
  have hh : 2 * (D ∩ (inside g A \ inside g (A \ A))).card + 1 ≤ 3 * A.card := by omega
  have hh' : (2 : ℝ) * (D ∩ (inside g A \ inside g (A \ A))).card + 1 ≤
      3 * A.card := by exact_mod_cast hh
  linarith only [hh', hr, hl]

#print axioms least_maximum
#print axioms touches_dense
#print axioms whole_dense


end
end RailBridge.Uniform
