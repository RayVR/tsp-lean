import FivePairs
import StarRounding
import UnionRigid

/-!
# Unique tight union on five ordered blocks

Five ordered blocks divide the vertex set `Σ i : Fin 5, W i`.
A subtour feasible point has tight suffix cuts on each block and one tight pair `{i, j}`.
No disjoint pair in the complement of `{i, j}` is tight.

If a second tight pair has one block in common with `{i, j}`, then submodularity gives a tight union.
The complement of that union then gives a disjoint tight pair.
Thus `{i, j}` and its complement are the only tight unions with two or more blocks on each side.
At an extreme point, the positive edges of a unique tight pair cannot form a star.
-/

namespace TightChain

open Finset FractionalCuts

variable {W : Fin 5 → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]

/-- If no disjoint pair is tight, show that `{i, j}` and its complement are the only tight unions. -/
theorem unique_tight_union_five
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ r (w : W r), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W r => w ≤ t).image (Sigma.mk r : W r → Σ m, W m)) = 2)
    {i j : Fin 5} (hij : i ≠ j)
    (hpair : FractionalCuts.cutWeight x (armUnion W {i, j}) = 2)
    (hno : ¬ ∃ k l : Fin 5, k ≠ l ∧
      k ∉ ({i, j} : Finset (Fin 5)) ∧ l ∉ ({i, j} : Finset (Fin 5)) ∧
      FractionalCuts.cutWeight x (armUnion W {k, l}) = 2) :
    ∀ S : Finset (Fin 5), 2 ≤ S.card → 2 ≤ Sᶜ.card →
      FractionalCuts.cutWeight x (armUnion W S) = 2 →
      S = {i, j} ∨ Sᶜ = {i, j} := by
  have hpair_unique : ∀ T : Finset (Fin 5), T.card = 2 →
      FractionalCuts.cutWeight x (armUnion W T) = 2 → T = {i, j} := by
    intro T hTcard hTcut
    by_contra hTne
    let P : Finset (Fin 5) := {i, j}
    have hPcard : P.card = 2 := Finset.card_pair hij
    have hinter_le : (P ∩ T).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans hPcard.le
    have hinter_ne_two : (P ∩ T).card ≠ 2 := by
      intro h2
      have hPeq : P ∩ T = P :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hTeq : P ∩ T = T :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hTne (hTeq.symm.trans hPeq)
    by_cases h0 : (P ∩ T).card = 0
    · have hdisj : Disjoint P T :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.mp hTcard
      have hk : k ∉ P := Finset.disjoint_right.mp hdisj (by simp)
      have hl : l ∉ P := Finset.disjoint_right.mp hdisj (by simp)
      exact hno ⟨k, l, hkl, hk, hl, hTcut⟩
    · have h1 : (P ∩ T).card = 1 := by omega
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
      have hunion_card : (P ∪ T).card = 3 := by
        have hadd := Finset.card_union_add_card_inter P T
        omega
      have hcompl_card : (P ∪ T)ᶜ.card = 2 := by
        have htot := Finset.card_add_card_compl (P ∪ T)
        rw [Fintype.card_fin] at htot
        omega
      obtain ⟨a, b, hab, hcompl_eq⟩ := Finset.card_eq_two.mp hcompl_card
      have hA_union : armUnion W P ∪ armUnion W T = armUnion W (P ∪ T) := by
        ext v
        simp [armUnion]
      have hA_inter : armUnion W P ∩ armUnion W T = armUnion W {m} := by
        ext v
        simp only [armUnion, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← Finset.mem_inter, hm, Finset.mem_singleton]
      have hsub := cutWeight_submodularity hx.symm (armUnion W P) (armUnion W T)
      rw [hA_union, hA_inter, hpair, hTcut] at hsub
      have hcut_m : FractionalCuts.cutWeight x (armUnion W {m}) = 2 :=
        cutWeight_armUnion_singleton m (ht m)
      have hcross_nn :
          0 ≤ FractionalCuts.crossWeight x
            (armUnion W P \ armUnion W T) (armUnion W T \ armUnion W P) :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hx.nonneg u v
      have hU_ne : (armUnion W (P ∪ T)).Nonempty := by
        refine ⟨⟨i, ⊤⟩, ?_⟩
        simp [armUnion, P]
      have hU_ne_univ : armUnion W (P ∪ T) ≠ Finset.univ := by
        intro hall
        have ha_in : (⟨a, ⊤⟩ : Σ r : Fin 5, W r) ∈ armUnion W (P ∪ T) := by
          rw [hall]
          exact Finset.mem_univ _
        have ha_compl : a ∈ (P ∪ T)ᶜ := by
          rw [hcompl_eq]
          simp
        exact (Finset.mem_compl.mp ha_compl) (Finset.mem_filter.mp ha_in).2
      have hcut_U_ge : 2 ≤ FractionalCuts.cutWeight x (armUnion W (P ∪ T)) :=
        hx.subtour (armUnion W (P ∪ T)) hU_ne hU_ne_univ
      have hcut_U : FractionalCuts.cutWeight x (armUnion W (P ∪ T)) = 2 := by
        linarith
      have hcut_ab : FractionalCuts.cutWeight x (armUnion W {a, b}) = 2 := by
        rw [← hcompl_eq, ← armUnion_compl, FractionalCuts.cutWeight_compl hx.symm]
        exact hcut_U
      have ha_not : a ∉ P := by
        have ha_compl : a ∈ (P ∪ T)ᶜ := by rw [hcompl_eq]; simp
        intro haP
        exact (Finset.mem_compl.mp ha_compl) (Finset.mem_union_left T haP)
      have hb_not : b ∉ P := by
        have hb_compl : b ∈ (P ∪ T)ᶜ := by rw [hcompl_eq]; simp
        intro hbP
        exact (Finset.mem_compl.mp hb_compl) (Finset.mem_union_left T hbP)
      exact hno ⟨a, b, hab, ha_not, hb_not, hcut_ab⟩
  intro S hS hSc hcut
  have htot := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at htot
  by_cases hS2 : S.card = 2
  · exact Or.inl (hpair_unique S hS2 hcut)
  · have hSc2 : Sᶜ.card = 2 := by omega
    have hcut_c : FractionalCuts.cutWeight x (armUnion W Sᶜ) = 2 := by
      rw [← armUnion_compl, FractionalCuts.cutWeight_compl hx.symm]
      exact hcut
    exact Or.inr (hpair_unique Sᶜ hSc2 hcut_c)

#print axioms unique_tight_union_five

/-- At an extreme point, a tight pair with a star implies a disjoint tight pair. -/
theorem star_forces_disjoint_pair
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ m, W m)) = 2)
    {i j : Fin 5} (hij : i ≠ j) (hpair : cutWeight x (armUnion W {i,j}) = 2)
    (a : W i) (hstar : ∀ u : W i, u ≠ a → ∀ v : W j, x ⟨i,u⟩ ⟨j,v⟩ = 0) :
    ∃ k l : Fin 5, k ≠ l ∧
      k ∉ ({i, j} : Finset (Fin 5)) ∧ l ∉ ({i, j} : Finset (Fin 5)) ∧
      cutWeight x (armUnion W {k, l}) = 2 := by
  by_contra hno
  have hf : SubtourFeasible x := hx.1
  obtain ⟨y, hy, hd, hr, hz, hty, hh, hp⟩ :=
    star_pair_round hf ht hij hpair a hstar
  have he : y = x := by
    refine tight_union_rigid hx ht ?_ hy hd hr hz hty
    intro S hS hSc he
    rcases unique_tight_union_five hf ht hij hpair hno S hS hSc he with hs | hs
    · rwa [hs]
    · rwa [← cutWeight_compl hy (armUnion W S), armUnion_compl, hs]
  subst y
  exact hno (exists_second_disjoint_tight_pair hf ht hh hij hpair)

#print axioms star_forces_disjoint_pair

end TightChain
