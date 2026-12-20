import FreeComponents
import RepairLaw

/-!
# Three sets that make the same connections

The number of components equals the repair rank plus one.
Select a minimal nonempty set with three or more edges for each merge on average.
It contains three disjoint sets that each make all the merges.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {D : Finset E}

theorem parts_repair [Nonempty V] (ha : Connected g univ) (D P : Finset E) :
    (clusters g (D ∪ Pᶜ) univ).parts.card = repairRank g D P + 1 := by
  have hge : repairRank g D P + 1 ≤ (clusters g (D ∪ Pᶜ) univ).parts.card := by
    obtain ⟨h, hh, hcard⟩ := repair_rank_labels ha D P
    have hb := label_bound (g := g) (X := D ∪ Pᶜ) h fun e he => hh e (by simpa using he)
    rw [hcard] at hb
    have hr : ((repairRank g D P + 1 : ℕ) : ℝ) ≤ ((clusters g (D ∪ Pᶜ) univ).parts.card : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  have hle : (clusters g (D ∪ Pᶜ) univ).parts.card - 1 ≤ repairRank g D P := by
    let π : V → ↥(clusters g (D ∪ Pᶜ) univ).parts := fun v =>
      ⟨(clusters g (D ∪ Pᶜ) univ).part v, (clusters g (D ∪ Pᶜ) univ).part_mem.mpr (mem_univ _)⟩
    obtain ⟨hs, -, he⟩ := free_fibres g (D ∪ Pᶜ)
    let f : V → V := fun v => Function.surjInv hs (π v)
    have hf : ∀ a, a ∈ D ∨ a ∉ P → f (g a).1 = f (g a).2 := fun a ha' =>
      congrArg (Function.surjInv hs) (he a (by simpa using ha'))
    have hcard : (univ.image f).card = (clusters g (D ∪ Pᶜ) univ).parts.card := by
      have himg : univ.image f = (univ : Finset ↥(clusters g (D ∪ Pᶜ) univ).parts).image
          (Function.surjInv hs) := by
        ext x
        simp only [mem_image, mem_univ, true_and, f]
        exact ⟨fun ⟨v, hv⟩ => ⟨π v, hv⟩,
          fun ⟨C, hC⟩ => let ⟨v, hv⟩ := hs C; ⟨v, (congrArg (Function.surjInv hs) hv).trans hC⟩⟩
      rw [himg, card_image_of_injective _ (Function.injective_surjInv hs), card_univ,
        Fintype.card_coe]
    rw [← hcard]
    exact labels_le_repair_rank ha f hf
  omega

#print axioms RailBridge.Uniform.parts_repair

theorem parts_union [Nonempty V] (ha : Connected g univ) (D A B : Finset E) :
    (clusters g (D ∪ A) univ).parts.card + (clusters g (D ∪ B) univ).parts.card ≤
      (clusters g (D ∪ (A ∪ B)) univ).parts.card +
        (clusters g (D ∪ (A ∩ B)) univ).parts.card := by
  have hr (S : Finset E) : (clusters g (D ∪ S) univ).parts.card =
      repairRank g D Sᶜ + 1 := by simpa using parts_repair ha D Sᶜ
  have h := repairRank_supermodular ha D Aᶜ Bᶜ
  rw [hr, hr, hr, hr, compl_inter, compl_union]
  omega

theorem parts_extension [Nonempty V] (ha : Connected g univ) (D : Finset E) :
    ∃ Z, Connected g (D ∪ Z) ∧ Z.card + 1 = (clusters g D univ).parts.card := by
  obtain ⟨Z, hz, hcost⟩ := fee_attained (w := fun _ => (1 : ℝ)) (X := D) ha
  refine ⟨Z,hz,?_⟩
  have hc := parts_repair ha D univ
  have he := repairRank_eq_fee ha D univ
  simp only [compl_univ, union_empty] at hc he
  rw [hcost, sum_const, nsmul_eq_mul, mul_one] at he
  have hZ : repairRank g D univ = Z.card := by exact_mod_cast he
  omega

theorem parts_completion [Nonempty V] (ha : Connected g univ)
    {Z : Finset E} (h : Connected g (D ∪ Z)) :
    (clusters g D univ).parts.card ≤ Z.card + 1 := by
  have hc := parts_repair ha D univ
  have hu := repair_rank_le ha h univ
  simp only [compl_univ, union_empty, inter_univ] at hc hu
  omega

#print axioms parts_union

/-!
# Three disjoint full repairs

Each set of priced edges must supply three times its repair rank.
-/

omit [Fintype V] [DecidableEq V] in
theorem three_full_repairs {F R : Finset E} (hg : Connected g univ)
    (hc : ∀ P, 3 * repairRank g R P ≤ (F ∩ P).card) :
    ∃ A B C : Finset E, A ⊆ F ∧ B ⊆ F ∧ C ⊆ F ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Connected g (R ∪ A) ∧ Connected g (R ∪ B) ∧ Connected g (R ∪ C) := by
  obtain ⟨G, hG, huse⟩ := repair_pack (I := Fin 3) (g := fun _ => g) (S := fun _ => R)
    (b := fun e => if e ∈ F then 1 else 0) (fun _ => hg) (fun P => by
      simpa [filter_mem_eq_inter, inter_comm] using hc P)
  have hsub (i : Fin 3) : G i ⊆ F := by
    intro e he
    have h1 : 1 ≤ ∑ k : Fin 3, if e ∈ G k then 1 else 0 := by
      simpa [he] using single_le_sum (f := fun k : Fin 3 => if e ∈ G k then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hle := h1.trans (huse e)
    by_contra hF
    simp [hF] at hle
  have hdisj {i j : Fin 3} (hij : i ≠ j) : Disjoint (G i) (G j) := by
    rw [disjoint_left]
    intro e hi hj
    have h2 : 2 ≤ ∑ k : Fin 3, if e ∈ G k then 1 else 0 := by
      have hsum := sum_le_sum_of_subset (f := fun k : Fin 3 => if e ∈ G k then 1 else 0)
        (subset_univ ({i, j} : Finset (Fin 3)))
      simpa only [sum_insert (show i ∉ ({j} : Finset (Fin 3)) by simp [hij]),
        sum_singleton, if_pos hi, if_pos hj, Nat.reduceAdd] using hsum
    have hle := h2.trans (huse e)
    split_ifs at hle <;> omega
  exact ⟨G 0, G 1, G 2, hsub 0, hsub 1, hsub 2,
    hdisj (by decide), hdisj (by decide), hdisj (by decide),
    hG 0, hG 1, hG 2⟩

#print axioms three_full_repairs

theorem span_dense [Nonempty V] (ha : Connected g univ)
    {F : Finset E} (hd : 3 * (clusters g D univ).parts.card ≤
      F.card + 3 * (clusters g (D ∪ F) univ).parts.card)
    (hm : ∀ T ⊂ F, T.card + 3 * (clusters g (D ∪ T) univ).parts.card ≤
      3 * (clusters g D univ).parts.card) :
    ∃ A B C : Finset E, A ⊆ F ∧ B ⊆ F ∧ C ⊆ F ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      (clusters g (D ∪ A) univ).parts.card = (clusters g (D ∪ F) univ).parts.card ∧
      (clusters g (D ∪ B) univ).parts.card = (clusters g (D ∪ F) univ).parts.card ∧
      (clusters g (D ∪ C) univ).parts.card = (clusters g (D ∪ F) univ).parts.card := by
  obtain ⟨Z, hz, hsize⟩ := parts_extension ha (D ∪ F)
  have htest (P : Finset E) : 3 * repairRank g (D ∪ Z) P ≤ (F ∩ P).card := by
    have hsum : (F \ P).card + (F ∩ P).card = F.card := card_sdiff_add_card_inter F P
    have hF : (F \ P).card + 3 * (clusters g (D ∪ (F \ P)) univ).parts.card ≤
        F.card + 3 * (clusters g (D ∪ F) univ).parts.card := by
      rcases (sdiff_subset : F \ P ⊆ F).eq_or_ssubset with h|h
      · rw [h]
      · exact (hm _ h).trans hd
    have hs := parts_union ha D F (Z ∪ Pᶜ)
    have hi : (clusters g (D ∪ (F ∩ (Z ∪ Pᶜ))) univ).parts.card ≤
        (clusters g (D ∪ (F \ P)) univ).parts.card := by
      apply clusters_mono
      exact union_subset_union_right (fun e he =>
        mem_inter.mpr ⟨(mem_sdiff.mp he).1, mem_union_right _
          (mem_compl.mpr (mem_sdiff.mp he).2)⟩)
    have h₀ : (clusters g (D ∪ (F ∪ (Z ∪ Pᶜ))) univ).parts.card = 1 := by
      rw [← union_assoc, ← union_assoc]
      apply (joins_iff univ_nonempty).mp
      exact fun v _ u _ f hf => hz f (fun e he => hf e (mem_inter.mpr
        ⟨mem_union_left _ he, mem_inside.mpr ⟨mem_univ _,mem_univ _⟩⟩)) v u
    rw [h₀, ← union_assoc, parts_repair ha] at hs
    omega
  have hfull (A : Finset E) (hA : A ⊆ F) (h : Connected g (D ∪ Z ∪ A)) :
      (clusters g (D ∪ A) univ).parts.card = (clusters g (D ∪ F) univ).parts.card := by
    rw [union_right_comm] at h
    exact le_antisymm ((parts_completion ha h).trans hsize.le)
      (clusters_mono (union_subset_union_right hA))
  obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC,ha',hb',hc'⟩ := three_full_repairs ha htest
  exact ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC,hfull _ hA ha',hfull _ hB hb',hfull _ hC hc'⟩

#print axioms span_dense


end
end RailBridge.Uniform
