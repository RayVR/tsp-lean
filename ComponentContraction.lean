import EvenComponents

/-!
# Components after vertex contraction

Contraction of one set can decrease the number of components.
Contraction of disjoint connected sets preserves the number of components.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private lemma paths_edge {e : E} (he : e ∈ X) :
    (paths g X univ).r (g e).1 (g e).2 :=
  fun _ hf => hf e (mem_inter.2 ⟨he, mem_inside.2 ⟨mem_univ _, mem_univ _⟩⟩)

private lemma paths_map {W : Type} [Fintype W] [DecidableEq W] {π : V → W} {v u : V}
    (h : (paths g X univ).r v u) :
    (paths (fun e => (π (g e).1, π (g e).2)) X univ).r (π v) (π u) :=
  fun f hf => h (f ∘ π) fun e he =>
    hf e (mem_inter.2 ⟨(mem_inter.1 he).1, mem_inside.2 ⟨mem_univ _, mem_univ _⟩⟩)

private lemma paths_mono {v u : V} (h : (paths g X U).r v u) :
    (paths g X univ).r v u :=
  fun f hf => h f fun e he =>
    hf e (mem_inter.2 ⟨(mem_inter.1 he).1, mem_inside.2 ⟨mem_univ _, mem_univ _⟩⟩)

omit [Fintype V] [DecidableEq V] in
private lemma descend_eq {W : Type} [Fintype W] [DecidableEq W]
    {π : V → W} (hs : Function.Surjective π)
    {f : V → Bool} (hfU : ∀ u₁ u₂, π u₁ = π u₂ → f u₁ = f u₂)
    (hfX : ∀ e ∈ X, f (g e).1 = f (g e).2) {v₁ v₂ : V}
    (hr : (paths (fun e => (π (g e).1, π (g e).2)) X univ).r (π v₁) (π v₂)) :
    f v₁ = f v₂ := by
  let F : W → Bool := fun w => f (hs w).choose
  have hF : ∀ v, F (π v) = f v := by
    intro v
    exact hfU _ _ (hs (π v)).choose_spec
  rw [← hF v₁, ← hF v₂]
  exact hr F fun e he => by
    rw [hF, hF]
    exact hfX e (mem_inter.1 he).1

private def foldPart {W : Type} [Fintype W] [DecidableEq W]
    (g : E → V × V) (X : Finset E) (π : V → W) (C : Finset V) : Finset W :=
  if h : C.Nonempty then
    (clusters (fun e => (π (g e).1, π (g e).2)) X univ).part (π h.choose)
  else ∅

private lemma foldPart_eq {W : Type} [Fintype W] [DecidableEq W]
    {π : V → W} {C : Finset V} (hC : C ∈ (clusters g X univ).parts) {v : V} (hv : v ∈ C) :
    foldPart g X π C = (clusters (fun e => (π (g e).1, π (g e).2)) X univ).part (π v) := by
  have hne : C.Nonempty := ⟨v, hv⟩
  rw [foldPart, dif_pos hne]
  have hrel : (paths g X univ).r hne.choose v := by
    have hv' : v ∈ (clusters g X univ).part hne.choose := by
      rwa [(clusters g X univ).part_eq_of_mem hC hne.choose_spec]
    exact (mem_part.1 hv').2.2
  exact (((clusters (fun e => (π (g e).1, π (g e).2)) X univ).mem_part_iff_part_eq_part
    (mem_univ _) (mem_univ _)).1
    (mem_part.2 ⟨mem_univ _, mem_univ _, paths_map hrel⟩)).symm

private def liftPart (g : E → V × V) (X : Finset E) (K : Finset V) : Finset V :=
  if h : K.Nonempty then (clusters g X univ).part h.choose else ∅

private lemma liftPart_eq {K : Finset V} (hK : K ∈ (clusters g X U).parts)
    {u : V} (hu : u ∈ K) :
    liftPart g X K = (clusters g X univ).part u := by
  have hne : K.Nonempty := ⟨u, hu⟩
  rw [liftPart, dif_pos hne]
  have hrel : (paths g X U).r hne.choose u := by
    have hu' : u ∈ (clusters g X U).part hne.choose := by
      rwa [(clusters g X U).part_eq_of_mem hK hne.choose_spec]
    exact (mem_part.1 hu').2.2
  exact (((clusters g X univ).mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).1
    (mem_part.2 ⟨mem_univ _, mem_univ _, paths_mono hrel⟩)).symm

private lemma mem_of_disjoint_fold {W : Type} [Fintype W] [DecidableEq W]
    {π : V → W} (hs : Function.Surjective π)
    (hp : ∀ v u, π v = π u ↔ v = u ∨ (v ∈ U ∧ u ∈ U))
    {C : Finset V} (hC : C ∈ (clusters g X univ).parts) (hdis : ¬ (C ∩ U).Nonempty)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ C)
    (hr : (paths (fun e => (π (g e).1, π (g e).2)) X univ).r (π v₁) (π v₂)) :
    v₂ ∈ C := by
  have hnotU : ∀ u ∈ U, u ∉ C := fun u hu huc => hdis ⟨u, mem_inter.2 ⟨huc, hu⟩⟩
  have hEq := descend_eq (g := g) (X := X) hs
    (f := fun v => decide (v ∈ C))
    (fun u₁ u₂ heq => by
      rcases (hp u₁ u₂).mp heq with rfl | ⟨hu₁,hu₂⟩
      · rfl
      · simp [hnotU u₁ hu₁, hnotU u₂ hu₂])
    (fun e he => by
      have hiff : (g e).1 ∈ C ↔ (g e).2 ∈ C := by
        rw [← (clusters g X univ).part_eq_of_mem hC hv₁]
        simp only [mem_part, mem_univ, true_and]
        exact ⟨fun h1 => (paths g X univ).iseqv.3 h1 (paths_edge he),
          fun h2 => (paths g X univ).iseqv.3 h2 ((paths g X univ).iseqv.2 (paths_edge he))⟩
      simp [hiff])
    hr
  simpa [hv₁] using hEq.symm

theorem clusters_fold {W : Type} [Fintype W] [DecidableEq W]
    {π : V → W} (hs : Function.Surjective π) (ha : U.Nonempty)
    (hp : ∀ v u, π v = π u ↔ v = u ∨ (v ∈ U ∧ u ∈ U)) :
    (clusters g X univ).parts.card + 1 ≤
     (clusters (fun e => (π (g e).1, π (g e).2)) X univ).parts.card +
       (clusters g X U).parts.card := by
  classical
  let P := clusters g X univ
  let Q := clusters (fun e => (π (g e).1, π (g e).2)) X univ
  let R := clusters g X U
  let T := P.parts.filter fun C => (C ∩ U).Nonempty
  let S := P.parts.filter fun C => ¬ (C ∩ U).Nonempty
  have hsplit : T.card + S.card = P.parts.card :=
    filter_card_add_filter_neg_card_eq_card _
  have hT : T.card ≤ R.parts.card := by
    calc
      T.card ≤ (R.parts.image (liftPart g X)).card := by
        refine card_le_card fun C hC => ?_
        rcases mem_filter.1 hC with ⟨hCP, ⟨u, hu⟩⟩
        rcases mem_inter.1 hu with ⟨huC, huU⟩
        refine mem_image.2 ⟨R.part u, R.part_mem.2 huU, ?_⟩
        rw [liftPart_eq (R.part_mem.2 huU) (R.mem_part_self.2 huU)]
        exact P.part_eq_of_mem hCP huC
      _ ≤ R.parts.card := card_image_le
  rcases ha with ⟨u₀, hu₀⟩
  let B₀ := Q.part (π u₀)
  have hB₀_not_mem : B₀ ∉ S.image (foldPart g X π) := by
    intro hmem
    rcases mem_image.1 hmem with ⟨C, hCS, hfold⟩
    rcases mem_filter.1 hCS with ⟨hCP, hdis⟩
    rcases P.nonempty_of_mem_parts hCP with ⟨v₁, hv₁⟩
    rw [foldPart_eq hCP hv₁] at hfold
    have hr := (mem_part.1 ((Q.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).2
      hfold.symm)).2.2
    exact hdis ⟨u₀, mem_inter.2 ⟨mem_of_disjoint_fold hs hp hCP hdis hv₁ hr, hu₀⟩⟩
  have hinj : Set.InjOn (foldPart g X π) (S : Set (Finset V)) := by
    intro C₁ hC₁ C₂ hC₂ hfold
    rcases mem_filter.1 hC₁ with ⟨hC₁P, hdis₁⟩
    rcases mem_filter.1 hC₂ with ⟨hC₂P, _⟩
    rcases P.nonempty_of_mem_parts hC₁P with ⟨v₁, hv₁⟩
    rcases P.nonempty_of_mem_parts hC₂P with ⟨v₂, hv₂⟩
    rw [foldPart_eq hC₁P hv₁, foldPart_eq hC₂P hv₂] at hfold
    have hr := (mem_part.1 ((Q.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).2
      hfold.symm)).2.2
    exact P.eq_of_mem_parts hC₁P hC₂P (mem_of_disjoint_fold hs hp hC₁P hdis₁ hv₁ hr) hv₂
  have hS : S.card + 1 ≤ Q.parts.card := by
    have hsub : insert B₀ (S.image (foldPart g X π)) ⊆ Q.parts := by
      intro B hB
      rcases mem_insert.1 hB with rfl | hB
      · exact Q.part_mem.2 (mem_univ _)
      · rcases mem_image.1 hB with ⟨C, hCS, rfl⟩
        have hCP : C ∈ P.parts := (mem_filter.1 hCS).1
        rcases P.nonempty_of_mem_parts hCP with ⟨v, hv⟩
        rw [foldPart_eq hCP hv]
        exact Q.part_mem.2 (mem_univ _)
    calc
      S.card + 1 = (S.image (foldPart g X π)).card + 1 := by
        rw [card_image_of_injOn hinj]
      _ = (insert B₀ (S.image (foldPart g X π))).card := by
        rw [card_insert_of_not_mem hB₀_not_mem]
      _ ≤ Q.parts.card := card_le_card hsub
  change P.parts.card + 1 ≤ Q.parts.card + R.parts.card
  omega

theorem clusters_fold_eq {W : Type} [Fintype W] [DecidableEq W]
    {π : V → W} (hs : Function.Surjective π)
    (h : ∀ v u, π v = π u → (paths g X univ).r v u) :
    (clusters g X univ).parts.card =
      (clusters (fun e => (π (g e).1, π (g e).2)) X univ).parts.card := by
  let P := clusters g X univ
  let Q := clusters (fun e => (π (g e).1, π (g e).2)) X univ
  have himg : P.parts.image (foldPart g X π) = Q.parts := by
    ext B
    constructor
    · intro hB
      rcases mem_image.1 hB with ⟨C, hCP, rfl⟩
      rcases P.nonempty_of_mem_parts hCP with ⟨v, hv⟩
      rw [foldPart_eq hCP hv]
      exact Q.part_mem.2 (mem_univ _)
    · intro hBQ
      rcases Q.nonempty_of_mem_parts hBQ with ⟨w, hw⟩
      rcases hs w with ⟨v, rfl⟩
      refine mem_image.2 ⟨P.part v, P.part_mem.2 (mem_univ _), ?_⟩
      rw [foldPart_eq (P.part_mem.2 (mem_univ _)) (P.mem_part_self.2 (mem_univ _))]
      exact Q.part_eq_of_mem hBQ hw
  have hinj : Set.InjOn (foldPart g X π) (P.parts : Set (Finset V)) := by
    intro C₁ hC₁ C₂ hC₂ hfold
    rcases P.nonempty_of_mem_parts hC₁ with ⟨v₁, hv₁⟩
    rcases P.nonempty_of_mem_parts hC₂ with ⟨v₂, hv₂⟩
    rw [foldPart_eq hC₁ hv₁, foldPart_eq hC₂ hv₂] at hfold
    have hr := (mem_part.1 ((Q.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).2
      hfold.symm)).2.2
    have hrel : (paths g X univ).r v₁ v₂ := by
      intro f hf
      refine descend_eq (g := g) (X := X) hs
        (fun u₁ u₂ heq => h u₁ u₂ heq f hf)
        (fun e he => hf e (mem_inter.2 ⟨he, mem_inside.2 ⟨mem_univ _, mem_univ _⟩⟩))
        hr
    have hv₂C₁ : v₂ ∈ C₁ := by
      rw [← P.part_eq_of_mem hC₁ hv₁]
      exact mem_part.2 ⟨mem_univ _, mem_univ _, hrel⟩
    exact P.eq_of_mem_parts hC₁ hC₂ hv₂C₁ hv₂
  rw [← himg, card_image_of_injOn hinj]

end
end RailBridge.Uniform

/-!
# Reduction by contraction

Contract a connected set of size `k` if its mean excess is at most `(k − 1)/6`.
The quotient satisfies the same cut and probability conditions.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

def Reduced (g : E → V × V) (w : Finset E → ℝ) : Prop :=
  ∀ U : Finset V, 2 ≤ U.card → Joins g univ U →
    ((U.card : ℝ) - 1) / 6 < excess g w U

private abbrev FoldV {V : Type} (U : Finset V) (r : V) : Type :=
  {v : V // v ∉ U ∨ v = r}

private def foldMap {V : Type} [DecidableEq V] (U : Finset V) (r : V) (v : V) : FoldV U r :=
  if hv : v ∈ U then ⟨r, Or.inr rfl⟩ else ⟨v, Or.inl hv⟩

private lemma foldMap_val {V : Type} [DecidableEq V] {U : Finset V} {r : V} (x : FoldV U r) :
    foldMap U r x.1 = x := by
  rcases x with ⟨v, hv⟩
  ext
  by_cases h : v ∈ U
  · simp only [foldMap, dif_pos h]
    exact (hv.resolve_left (not_not.mpr h)).symm
  · simp only [foldMap, dif_neg h]

private lemma foldMap_surjective {V : Type} [DecidableEq V] {U : Finset V} {r : V} :
    Function.Surjective (foldMap U r) :=
  fun x => ⟨x.1, foldMap_val x⟩

private lemma foldMap_eq_iff {V : Type} [DecidableEq V] {U : Finset V} {r : V}
    (hr : r ∈ U) (v u : V) :
    foldMap U r v = foldMap U r u ↔ v = u ∨ (v ∈ U ∧ u ∈ U) := by
  by_cases hv : v ∈ U <;> by_cases hu : u ∈ U
  · simp [foldMap, hv, hu]
  · simp only [foldMap, dif_pos hv, dif_neg hu, Subtype.mk.injEq]
    exact ⟨fun h => (hu (h ▸ hr)).elim, fun h =>
      (h.elim (fun hvu => hu (hvu ▸ hv)) fun h' => hu h'.2).elim⟩
  · simp only [foldMap, dif_neg hv, dif_pos hu, Subtype.mk.injEq]
    exact ⟨fun h => (hv (h.symm ▸ hr)).elim, fun h =>
      (h.elim (fun hvu => hv (hvu.symm ▸ hu)) fun h' => hv h'.1).elim⟩
  · simp [foldMap, hv, hu]

private lemma card_foldV {r : V} (hr : r ∈ U) :
    Fintype.card (FoldV U r) + U.card = Fintype.card V + 1 := by
  have hset : (univ.filter fun v : V => v ∉ U ∨ v = r) = insert r (univ \ U) := by
    ext v
    simp [or_comm]
  have hcard : Fintype.card (FoldV U r) = (univ \ U).card + 1 := by
    rw [Fintype.card_subtype, hset, card_insert_of_not_mem (by simp [hr])]
  have hsdiff : (univ \ U).card + U.card = Fintype.card V := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ U),
      card_univ]
  omega

omit [DecidableEq E] in
private lemma wide_fold {W : Type} [Fintype W] [DecidableEq W]
    {π : V → W} (hs : Function.Surjective π) (hg : Wide g) :
    Wide (fun e => (π (g e).1, π (g e).2)) := by
  intro B hBne hBnu
  let A : Finset V := univ.filter fun v => π v ∈ B
  have hAne : A.Nonempty := by
    rcases hBne with ⟨w, hw⟩
    rcases hs w with ⟨v, rfl⟩
    exact ⟨v, mem_filter.mpr ⟨mem_univ v, hw⟩⟩
  have hAnu : A ≠ univ := by
    intro hA
    apply hBnu
    ext w
    simp only [mem_univ, iff_true]
    rcases hs w with ⟨v, rfl⟩
    have hv : v ∈ A := hA.symm ▸ mem_univ v
    exact (mem_filter.mp hv).2
  have hborder : border (fun e => (π (g e).1, π (g e).2)) B = border g A := by
    ext e
    simp [A]
  rw [hborder]
  exact hg A hAne hAnu

theorem project_void {W : Type} [Fintype W] [DecidableEq W]
    {π : V → W} (hs : Function.Surjective π) (hw : VoidLaw g w)
    (hf : ∀ u v, π u = π v → (paths g D univ).r u v)
    (he : ∀ e ∈ D, π (g e).1 = π (g e).2) :
    VoidLaw (fun e => (π (g e).1, π (g e).2)) w := by
  refine ⟨hw.1, hw.2.1, fun M hM => ?_⟩
  have hMg : ∀ e ∈ M, (g e).1 ≠ (g e).2 :=
    fun e he h => hM e he (congrArg π h)
  have hpath : ∀ u v, π u = π v → (paths g (univ \ M) univ).r u v := by
    intro u v h f hF
    refine hf u v h f fun e hs' => hF e ?_
    obtain ⟨hD,hi⟩ := mem_inter.mp hs'
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hm => hM e hm (he e hD)⟩,hi⟩
  rw [hw.2.2 M hMg, clusters_fold_eq hs hpath]

private lemma voidLaw_fold {W : Type} [Fintype W] [DecidableEq W]
    {π : V → W} (hs : Function.Surjective π)
    (hp : ∀ v u, π v = π u ↔ v = u ∨ (v ∈ U ∧ u ∈ U))
    (hJU : Joins g univ U) (hw : VoidLaw g w) :
    VoidLaw (fun e => (π (g e).1, π (g e).2)) w := by
  refine project_void (D := inside g U) hs hw ?_ (fun e h => (hp _ _).mpr (.inr (mem_inside.mp h)))
  intro u v h f hf
  rcases (hp u v).mp h with rfl | ⟨hu,hv⟩
  · rfl
  exact hJU u hu v hv f fun e he => hf e
    (mem_inter.mpr ⟨(mem_inter.mp he).2,mem_inside.mpr ⟨mem_univ _,mem_univ _⟩⟩)

private lemma excess_fold {W : Type} [Fintype W] [DecidableEq W]
    {π : V → W} (hs : Function.Surjective π) (ha : U.Nonempty)
    (hp : ∀ v u, π v = π u ↔ v = u ∨ (v ∈ U ∧ u ∈ U))
    (hw0 : ∀ X, 0 ≤ w X) :
    excess g w univ ≤
      excess (fun e => (π (g e).1, π (g e).2)) w univ + excess g w U := by
  rw [excess, excess, excess, ← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  have hnat := clusters_fold (g := g) (X := X) hs ha hp
  have hreal : ((clusters g X univ).parts.card : ℝ) - 1 ≤
      (((clusters (fun e => (π (g e).1, π (g e).2)) X univ).parts.card : ℝ) - 1) +
        (((clusters g X U).parts.card : ℝ) - 1) := by
    have hcast : ((clusters g X univ).parts.card : ℝ) + 1 ≤
        ((clusters (fun e => (π (g e).1, π (g e).2)) X univ).parts.card : ℝ) +
          ((clusters g X U).parts.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  calc
    w X * (((clusters g X univ).parts.card : ℝ) - 1)
      ≤ w X * ((((clusters (fun e => (π (g e).1, π (g e).2)) X univ).parts.card : ℝ) - 1) +
          (((clusters g X U).parts.card : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hreal (hw0 X)
    _ = w X * (((clusters (fun e => (π (g e).1, π (g e).2)) X univ).parts.card : ℝ) - 1) +
          w X * (((clusters g X U).parts.card : ℝ) - 1) :=
        mul_add _ _ _

theorem six_reduce
    (core : ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (G : E → W × W), Wide G → VoidLaw G w → Reduced G w →
       excess G w univ ≤ ((Fintype.card W : ℝ) - 1) / 6)
    [Nonempty V] (hg : Wide g) (hw : VoidLaw g w) :
    excess g w univ ≤ ((Fintype.card V : ℝ) - 1) / 6 := by
  have hmain : ∀ n : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (G : E → W × W), Fintype.card W = n → Wide G → VoidLaw G w →
      excess G w univ ≤ ((Fintype.card W : ℝ) - 1) / 6 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ _ G hcard hG hGw
      by_cases hred : Reduced G w
      · exact core W G hG hGw hred
      · unfold Reduced at hred
        push_neg at hred
        rcases hred with ⟨U, hU2, hJU, hexU⟩
        have hUne : U.Nonempty := card_pos.mp (by omega)
        rcases hUne with ⟨r, hr⟩
        let W' := FoldV U r
        let π := foldMap U r
        let G' : E → W' × W' := fun e => (π (G e).1, π (G e).2)
        haveI : Nonempty W' := ⟨⟨r, Or.inr rfl⟩⟩
        have hs : Function.Surjective π := foldMap_surjective
        have hp : ∀ v u, π v = π u ↔ v = u ∨ (v ∈ U ∧ u ∈ U) := foldMap_eq_iff hr
        have hcard' : Fintype.card W' + U.card = Fintype.card W + 1 := card_foldV hr
        have hlt : Fintype.card W' < n := by omega
        have hih := ih (Fintype.card W') hlt W' G' rfl (wide_fold hs hG)
          (voidLaw_fold hs hp hJU hGw)
        have hex := excess_fold (g := G) hs ⟨r, hr⟩ hp hGw.1
        have hcardR : (Fintype.card W' : ℝ) + (U.card : ℝ) = (Fintype.card W : ℝ) + 1 := by
          exact_mod_cast hcard'
        linarith
  exact hmain (Fintype.card V) V g rfl hg hw

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.six_reduce
