import FourLegCuts
import TwoLegShore

/-!
# Subtour feasibility on four tight legs with one tight pair

Four finite linear legs divide the vertex set `Σ i : Fin 4, W i`.
A symmetric matrix has nonnegative entries, a zero diagonal, and row sum `2` at each vertex.
Each suffix is tight. The union of two specified blocks is also tight.
Then the matrix is subtour feasible.
The other bundle masses have no additional restrictions.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

/-- Show that each vertex has degree `2` when the diagonal is `0` and each row sum is `2`. -/
lemma degree_eq_two_of_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hdiag : ∀ v, x v v = 0) (hrow : ∀ v, ∑ w, x v w = 2) (v : V) :
    FractionalCuts.degree x v = 2 := by
  unfold FractionalCuts.degree FractionalCuts.cutWeight FractionalCuts.crossWeight
  rw [Finset.sum_singleton]
  have hsplit := Finset.add_sum_erase Finset.univ (fun w => x v w) (Finset.mem_univ v)
  dsimp only at hsplit
  have herase : Finset.univ.erase v = ({v} : Finset V)ᶜ := by
    ext w
    simp [eq_comm]
  rw [herase, hdiag v, zero_add] at hsplit
  exact hsplit.trans (hrow v)

/-- Show that the cross weight between two disjoint tight sets with a tight union is `1`. -/
lemma crossWeight_eq_one_of_tight_union {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hsym : ∀ u v, x u v = x v u)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : FractionalCuts.cutWeight x A = 2)
    (hB : FractionalCuts.cutWeight x B = 2)
    (hAB : FractionalCuts.cutWeight x (A ∪ B) = 2) :
    FractionalCuts.crossWeight x A B = 1 := by
  have hunion := cutWeight_union_of_disjoint hsym hdisj
  linarith

/-- Show that `crossWeight` increases with the two sets for nonnegative weights. -/
lemma crossWeight_mono {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hnn : ∀ u v, 0 ≤ x u v)
    {A₁ A₂ B₁ B₂ : Finset V} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    FractionalCuts.crossWeight x A₁ B₁ ≤ FractionalCuts.crossWeight x A₂ B₂ := by
  unfold FractionalCuts.crossWeight
  calc
    ∑ u ∈ A₁, ∑ v ∈ B₁, x u v ≤ ∑ u ∈ A₁, ∑ v ∈ B₂, x u v :=
      Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hB fun v _ _ => hnn u v
    _ ≤ ∑ u ∈ A₂, ∑ v ∈ B₂, x u v :=
      Finset.sum_le_sum_of_subset_of_nonneg hA fun u _ _ =>
        Finset.sum_nonneg fun v _ => hnn u v

/-- Combine the subset bounds for disjoint tight sets with a tight union. -/
theorem cutWeight_subset_union_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hsym : ∀ u v, x u v = x v u) (hnn : ∀ u v, 0 ≤ x u v)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAcut : FractionalCuts.cutWeight x A = 2)
    (hBcut : FractionalCuts.cutWeight x B = 2)
    (hABcut : FractionalCuts.cutWeight x (A ∪ B) = 2)
    (hA : ∀ T ⊆ A, T.Nonempty → 2 ≤ FractionalCuts.cutWeight x T)
    (hB : ∀ T ⊆ B, T.Nonempty → 2 ≤ FractionalCuts.cutWeight x T) :
    ∀ T ⊆ A ∪ B, T.Nonempty → 2 ≤ FractionalCuts.cutWeight x T := by
  intro T hTAB hTne
  let T₁ : Finset V := T ∩ A
  let T₂ : Finset V := T ∩ B
  have hT₁A : T₁ ⊆ A := Finset.inter_subset_right
  have hT₂B : T₂ ⊆ B := Finset.inter_subset_right
  have hdisjT : Disjoint T₁ T₂ := hdisj.mono hT₁A hT₂B
  have hunionT : T₁ ∪ T₂ = T := by
    ext v
    simp only [T₁, T₂, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases Finset.mem_union.mp (hTAB hv) with hvA | hvB
      · exact Or.inl ⟨hv, hvA⟩
      · exact Or.inr ⟨hv, hvB⟩
  by_cases h1 : T₁.Nonempty
  · by_cases h2 : T₂.Nonempty
    · have hcut1 : 2 ≤ FractionalCuts.cutWeight x T₁ := hA T₁ hT₁A h1
      have hcut2 : 2 ≤ FractionalCuts.cutWeight x T₂ := hB T₂ hT₂B h2
      have hcross_eq : FractionalCuts.crossWeight x A B = 1 :=
        crossWeight_eq_one_of_tight_union hsym hdisj hAcut hBcut hABcut
      have hcross_le : FractionalCuts.crossWeight x T₁ T₂ ≤ 1 := by
        rw [← hcross_eq]
        exact crossWeight_mono hnn hT₁A hT₂B
      have hsplit := cutWeight_union_of_disjoint hsym hdisjT
      rw [hunionT] at hsplit
      linarith
    · have hT₂empty : T₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
      have hTeq : T = T₁ := by
        rw [← hunionT, hT₂empty, Finset.union_empty]
      rw [hTeq]
      exact hA T₁ hT₁A h1
  · have hT₁empty : T₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
    have hTeq : T = T₂ := by
      rw [← hunionT, hT₁empty, Finset.empty_union]
    rw [hTeq]
    exact hB T₂ hT₂B (hTeq ▸ hTne)

/-- Each nonempty subset of a tight leg gives a cut of weight two or more. -/
theorem cutWeight_subset_leg_ge_two {W V : Type*}
    [Fintype W] [LinearOrder W] [OrderTop W] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hsym : ∀ u v, x u v = x v u) (hnn : ∀ u v, 0 ≤ x u v)
    (hdeg : ∀ v, FractionalCuts.degree x v = 2)
    (q : W → V) (hq : Function.Injective q)
    (ht : ∀ w : W, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W => w ≤ t).image q) = 2) :
    ∀ T ⊆ Finset.univ.image q, T.Nonempty → 2 ≤ FractionalCuts.cutWeight x T := by
  have hsuf : ∀ n : ℕ, ∀ w : W,
      (Finset.univ.filter fun t : W => w ≤ t).card = n →
      ∀ T ⊆ (Finset.univ.filter fun t : W => w ≤ t).image q,
        T.Nonempty → 2 ≤ FractionalCuts.cutWeight x T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw T hT hTne
      by_cases htop : w = ⊤
      · subst htop
        have hfilt : (Finset.univ.filter fun t : W => (⊤ : W) ≤ t) = {⊤} := by
          ext t
          simp [top_le_iff]
        rw [hfilt, Finset.image_singleton] at hT
        rcases Finset.subset_singleton_iff.mp hT with rfl | rfl
        · exact False.elim (Finset.not_nonempty_empty hTne)
        · exact le_of_eq (hdeg (q ⊤)).symm
      · have hgt_ne : (Finset.univ.filter fun t : W => w < t).Nonempty :=
          ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ ⊤, lt_top_iff_ne_top.mpr htop⟩⟩
        let next : W := (Finset.univ.filter fun t : W => w < t).min' hgt_ne
        have hnext_gt : w < next := (Finset.mem_filter.mp (Finset.min'_mem _ hgt_ne)).2
        have hfilt_eq :
            (Finset.univ.filter fun t : W => w ≤ t) =
              insert w (Finset.univ.filter fun t : W => next ≤ t) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hwt
            rcases eq_or_lt_of_le hwt with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩))
          · rintro (rfl | hnt)
            · exact le_rfl
            · exact le_of_lt (lt_of_lt_of_le hnext_gt hnt)
        have hw_not_mem : w ∉ Finset.univ.filter (fun t : W => next ≤ t) := by
          simp [not_le_of_gt hnext_gt]
        have hcard_lt : (Finset.univ.filter fun t : W => next ≤ t).card < n := by
          rw [← hw, hfilt_eq, Finset.card_insert_of_not_mem hw_not_mem]
          exact Nat.lt_succ_self _
        have himage_eq :
            (Finset.univ.filter fun t : W => w ≤ t).image q =
              {q w} ∪ (Finset.univ.filter fun t : W => next ≤ t).image q := by
          rw [hfilt_eq, Finset.image_insert, Finset.insert_eq]
        have hdisj :
            Disjoint ({q w} : Finset V) ((Finset.univ.filter fun t : W => next ≤ t).image q) := by
          rw [Finset.disjoint_singleton_left]
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨t, htmem, hqt⟩
          have hnt : next ≤ t := (Finset.mem_filter.mp htmem).2
          have hwt : t = w := hq hqt
          subst hwt
          exact not_le_of_gt hnext_gt hnt
        have hsing_sub :
            ∀ U ⊆ ({q w} : Finset V), U.Nonempty → 2 ≤ FractionalCuts.cutWeight x U := by
          intro U hU hUne
          rcases Finset.subset_singleton_iff.mp hU with rfl | rfl
          · exact False.elim (Finset.not_nonempty_empty hUne)
          · exact le_of_eq (hdeg (q w)).symm
        have hABcut :
            FractionalCuts.cutWeight x
              ({q w} ∪ (Finset.univ.filter fun t : W => next ≤ t).image q) = 2 := by
          rw [← himage_eq]
          exact ht w
        rw [himage_eq] at hT
        exact cutWeight_subset_union_ge_two hsym hnn hdisj (hdeg (q w)) (ht next) hABcut
          hsing_sub (ih _ hcard_lt next rfl) T hT hTne
  let m : W := Finset.univ.min' ⟨⊤, Finset.mem_univ ⊤⟩
  have hfilt : (Finset.univ.filter fun t : W => m ≤ t) = Finset.univ := by
    ext t
    simp [m, Finset.min'_le]
  intro T hT hTne
  rw [← hfilt] at hT
  exact hsuf _ m rfl T hT hTne

/-- Show the submodularity identity for symmetric edge weights. -/
lemma cutWeight_submodularity {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hsym : ∀ u v, x u v = x v u) (U W : Finset V) :
    FractionalCuts.cutWeight x U + FractionalCuts.cutWeight x W =
      FractionalCuts.cutWeight x (U ∩ W) + FractionalCuts.cutWeight x (U ∪ W) +
        2 * FractionalCuts.crossWeight x (U \ W) (W \ U) := by
  have h := FractionalCuts.posimodularity hsym U Wᶜ
  have h1 : U \ Wᶜ = U ∩ W := by ext v; simp
  have h2 : Wᶜ \ U = (U ∪ W)ᶜ := by ext v; simp [and_comm]
  have h3 : U ∩ Wᶜ = U \ W := by ext v; simp
  have h4 : (U ∪ Wᶜ)ᶜ = W \ U := by ext v; simp [and_comm]
  rw [h1, h2, FractionalCuts.cutWeight_compl hsym, h3, h4,
    FractionalCuts.cutWeight_compl hsym] at h
  exact h

/-- Show that `x` is subtour feasible from a tight shore `S`.
Each nonempty subset of either shore gives a cut of weight two or more. -/
theorem subtourFeasible_of_tight_shore {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ}
    (hsym : ∀ u v, x u v = x v u)
    (hdiag : ∀ v, x v v = 0)
    (hnn : ∀ u v, 0 ≤ x u v)
    (hrow : ∀ v, ∑ w, x v w = 2)
    {S : Finset V} (hScut : FractionalCuts.cutWeight x S = 2)
    (hS : ∀ T ⊆ S, T.Nonempty → 2 ≤ FractionalCuts.cutWeight x T)
    (hSc : ∀ T ⊆ Sᶜ, T.Nonempty → 2 ≤ FractionalCuts.cutWeight x T) :
    FractionalCuts.SubtourFeasible x := by
  refine ⟨hsym, hdiag, hnn, degree_eq_two_of_row_sum hdiag hrow, ?_⟩
  intro U hUne hUuniv
  by_cases hUSc : U ⊆ Sᶜ
  · exact hSc U hUSc hUne
  · by_cases hScU : Sᶜ ⊆ U
    · have hUcS : Uᶜ ⊆ S := by
        intro v hv
        by_contra hvS
        exact (Finset.mem_compl.mp hv) (hScU (Finset.mem_compl.mpr hvS))
      have hUcne : Uᶜ.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        exact hUuniv (by rw [← compl_compl U, h, Finset.compl_empty])
      rw [← FractionalCuts.cutWeight_compl hsym U]
      exact hS Uᶜ hUcS hUcne
    · obtain ⟨a, haU, haSc⟩ := Finset.not_subset.mp hUSc
      have haS : a ∈ S := by
        simpa using haSc
      have hIS_ne : (U ∩ S).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨haU, haS⟩⟩
      obtain ⟨b, hbSc, hbU⟩ := Finset.not_subset.mp hScU
      have hbS : b ∉ S := Finset.mem_compl.mp hbSc
      have hUSc_ne : (U ∪ S)ᶜ.Nonempty := ⟨b, by simp [hbU, hbS]⟩
      have hUSc_sub : (U ∪ S)ᶜ ⊆ Sᶜ :=
        Finset.compl_subset_compl.mpr Finset.subset_union_right
      have hcut1 : 2 ≤ FractionalCuts.cutWeight x (U ∩ S) :=
        hS (U ∩ S) Finset.inter_subset_right hIS_ne
      have hcut2 : 2 ≤ FractionalCuts.cutWeight x (U ∪ S) := by
        rw [← FractionalCuts.cutWeight_compl hsym (U ∪ S)]
        exact hSc (U ∪ S)ᶜ hUSc_sub hUSc_ne
      have hcross_nn : 0 ≤ FractionalCuts.crossWeight x (U \ S) (S \ U) :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hnn u v
      have hsub := cutWeight_submodularity hsym U S
      linarith

private lemma exists_compl_pair_fin4 {i j : Fin 4} (hij : i ≠ j) :
    ∃ k l : Fin 4, k ≠ l ∧ ({i, j} : Finset (Fin 4))ᶜ = {k, l} := by
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim (hij rfl)
    | exact ⟨2, 3, by decide, by decide⟩
    | exact ⟨1, 3, by decide, by decide⟩
    | exact ⟨1, 2, by decide, by decide⟩
    | exact ⟨0, 3, by decide, by decide⟩
    | exact ⟨0, 2, by decide, by decide⟩
    | exact ⟨0, 1, by decide, by decide⟩

/-- Show that four tight suffix legs with one tight pair cut give a subtour feasible point. -/
theorem four_leg_subtourFeasible
    {W : Fin 4 → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hsym : ∀ u v, x u v = x v u)
    (hdiag : ∀ v, x v v = 0)
    (hnn : ∀ u v, 0 ≤ x u v)
    (hrow : ∀ v, ∑ w, x v w = 2)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hpair : ∃ i j : Fin 4, i ≠ j ∧ FractionalCuts.cutWeight x (block i ∪ block j) = 2) :
    FractionalCuts.SubtourFeasible x := by
  obtain ⟨i, j, hij, hcut_ij⟩ := hpair
  have hdeg : ∀ v, FractionalCuts.degree x v = 2 := degree_eq_two_of_row_sum hdiag hrow
  have hblock_cut : ∀ r : Fin 4, FractionalCuts.cutWeight x (block (W := W) r) = 2 := fun r =>
    cutWeight_image_of_tight_suffix (Sigma.mk r : W r → Σ k, W k) (ht r)
  have hblock_sub : ∀ r : Fin 4, ∀ T ⊆ block (W := W) r, T.Nonempty →
      2 ≤ FractionalCuts.cutWeight x T := fun r =>
    cutWeight_subset_leg_ge_two hsym hnn hdeg (Sigma.mk r : W r → Σ k, W k)
      (fun _ _ h => by cases h; rfl) (ht r)
  have hS : ∀ T ⊆ block (W := W) i ∪ block (W := W) j, T.Nonempty →
      2 ≤ FractionalCuts.cutWeight x T :=
    cutWeight_subset_union_ge_two hsym hnn (disjoint_block hij)
      (hblock_cut i) (hblock_cut j) hcut_ij (hblock_sub i) (hblock_sub j)
  obtain ⟨k, l, hkl, hcompl_fin⟩ := exists_compl_pair_fin4 hij
  have hcompl :
      (block (W := W) i ∪ block (W := W) j)ᶜ = block (W := W) k ∪ block (W := W) l := by
    ext p
    have hmem := Finset.ext_iff.mp hcompl_fin p.1
    simp only [Finset.mem_compl, Finset.mem_union, mem_block_iff, Finset.mem_insert,
      Finset.mem_singleton] at hmem ⊢
    exact hmem
  have hcut_kl : FractionalCuts.cutWeight x (block (W := W) k ∪ block (W := W) l) = 2 := by
    rw [← hcompl, FractionalCuts.cutWeight_compl hsym]
    exact hcut_ij
  have hSc : ∀ T ⊆ (block (W := W) i ∪ block (W := W) j)ᶜ, T.Nonempty →
      2 ≤ FractionalCuts.cutWeight x T := by
    rw [hcompl]
    exact cutWeight_subset_union_ge_two hsym hnn (disjoint_block hkl)
      (hblock_cut k) (hblock_cut l) hcut_kl (hblock_sub k) (hblock_sub l)
  exact subtourFeasible_of_tight_shore hsym hdiag hnn hrow hcut_ij hS hSc

#print axioms cutWeight_subset_union_ge_two
#print axioms cutWeight_subset_leg_ge_two
#print axioms subtourFeasible_of_tight_shore
#print axioms four_leg_subtourFeasible

end TightChain
