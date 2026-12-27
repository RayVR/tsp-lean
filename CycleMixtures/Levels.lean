import SingletonParity

/-!
# Levels for a mixture of even edge sets

The root is a free part of largest total vertex weight.
Each other part uses its minimum cut to that root.
Every cut in the quotient preserves the original boundary.
Each such part has at most half of the total weight.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {w : V → ℝ} {a b : ℝ} {cap : ℝ}

/-- A cut with two times k exits must pay for both parts of the mixture. -/
def Fits (g : E → V × V) (w : V → ℝ) (cap : ℝ) (a b : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ univ → ∀ k : ℕ, (border g S).card = 2 * k →
    2 * a * (1 / (2 : ℝ) ^ k) +
      (1 - a) * min cap (min (∑ v ∈ S, w v) (∑ v ∈ univ \ S, w v)) ≤ b * k

omit [DecidableEq E] in
private theorem minimum_separators (he : EvenState g univ) (r : V) :
    ∃ k : V → ℕ, supports g r k ∧
      ∀ u, u ≠ r → ∃ B : Finset V, u ∈ B ∧ r ∉ B ∧ (border g B).card = 2 * k u := by
  let F (u : V) := univ.filter fun B : Finset V => u ∈ B ∧ r ∉ B
  have choose (u : V) : ∃ B : Finset V, u ≠ r →
      u ∈ B ∧ r ∉ B ∧ ∀ S : Finset V, u ∈ S → r ∉ S →
      (border g B).card ≤ (border g S).card := by
    by_cases hr : u = r
    · exact ⟨∅,fun h => (h hr).elim⟩
    have hm : {u} ∈ F u := mem_filter.mpr ⟨mem_univ _, by simp [Ne.symm hr]⟩
    obtain ⟨B,hB,hmin⟩ := exists_min_image (F u) (fun A => (border g A).card) ⟨_,hm⟩
    exact ⟨B,fun _ => ⟨(mem_filter.mp hB).2.1,(mem_filter.mp hB).2.2,fun S hu hr' =>
      hmin S (mem_filter.mpr ⟨mem_univ _,hu,hr'⟩)⟩⟩
  choose B hB using choose
  choose k hk using fun u => even_border he (B u)
  refine ⟨k,fun S => ⟨?_,even_border he S⟩,fun u hu =>
    ⟨B u,(hB u hu).1,(hB u hu).2.1,by rw [hk,two_mul]⟩⟩
  suffices demand r k S ≤ (border g S).card / 2 by omega
  refine Finset.sup_le fun u _ => ?_
  by_cases h : u ∈ S ↔ r ∈ S
  · simp [h]
  rw [if_neg h]
  have hn : u ≠ r := by rintro rfl; exact h Iff.rfl
  have hle := (hB u hn).2.2
  by_cases hu : u ∈ S
  · have h1 := hle S hu (fun hr => h ⟨fun _ => hr, fun _ => hu⟩)
    have := hk u
    omega
  have h1 := hle (univ \ S) (by simp [hu]) (by simp; tauto)
  rw [compl_border] at h1
  have := hk u
  omega

private theorem levels [Nonempty V] (he : EvenState g univ) (hw : ∀ v, 0 ≤ w v)
    (ha : a ≤ 1) (hb : 0 ≤ b) (hfit : Fits g w cap a b) (D : Finset E) :
    let C := (clusters g D univ).parts
    let π : V → ↥C := fun v => ⟨(clusters g D univ).part v,
      (clusters g D univ).part_mem.mpr (mem_univ _)⟩
    let H : E → ↥C × ↥C := fun e => (π (g e).1,π (g e).2)
    ∃ (r : ↥C) (k : ↥C → ℕ), supports H r k ∧
      (∀ B ∈ C.erase r.val, ∑ v ∈ B, w v ≤ ∑ v ∈ univ \ B, w v) ∧
      ∀ u : ↥C, u ≠ r → 2 * a * (1 / (2 : ℝ) ^ k u) +
        (1 - a) * min cap (∑ v ∈ u.val, w v) ≤ b * (border g u.val).card / 2 := by
  intro C π H
  have hf (u : ↥C) (v : V) : π v = u ↔ v ∈ u.val := by
    rw [Subtype.ext_iff]
    exact ⟨fun h => h ▸ (clusters g D univ).mem_part_self.mpr (mem_univ _),
      fun h => (clusters g D univ).part_eq_of_mem u.property h⟩
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun u : ↥C => ∑ v ∈ u.val, w v)
    ⟨π (Classical.arbitrary V),mem_univ _⟩
  have hh : EvenState H univ := fun f => he (f ∘ π)
  obtain ⟨k,hk,hB⟩ := minimum_separators hh r
  refine ⟨r,k,hk,?_,fun u hu => ?_⟩
  · intro B hB
    obtain ⟨hne,hmem⟩ := mem_erase.mp hB
    refine (hr ⟨B,hmem⟩ (mem_univ _)).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hw v))
    exact fun v hv => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp
      ((clusters g D univ).disjoint r.property hmem hne.symm) hv⟩
  obtain ⟨B,hU,hR,hsize⟩ := hB u hu
  let S := univ.filter fun v => π v ∈ B
  have hs : u.val ⊆ S := fun v hv =>
    mem_filter.mpr ⟨mem_univ _,by rwa [(hf u v).mpr hv]⟩
  have hs' : r.val ⊆ univ \ S := fun v hv => by simp [S,(hf r v).mpr hv,hR]
  have hn := ((clusters g D univ).nonempty_of_mem_parts u.property).mono hs
  have hne := ((clusters g D univ).nonempty_of_mem_parts r.property).mono hs'
  have hu' : S ≠ univ := by
    intro e
    rw [e,sdiff_self] at hne
    exact not_nonempty_empty hne
  have hb1 : border H B = border g S := by ext; simp [H,S]
  rw [hb1] at hsize
  have hf1 := hfit S hn hu' (k u) hsize
  have ht : 2 * k u ≤ (border g u.val).card := by
    have hle := level_le (A := {u}) (v := u) (r := r) k (by simp [Ne.symm hu])
    have hs1 : border H {u} = border g u.val := by ext; simp [H,hf]
    rw [← hs1]
    exact (Nat.mul_le_mul_left _ hle).trans (hk {u}).1
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_min le_rfl
    (le_min (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hw i))
      ((hr u (mem_univ _)).trans
        (sum_le_sum_of_subset_of_nonneg hs' (fun i _ _ => hw i))))) (sub_nonneg.mpr ha)))
    (hf1.trans ?_)
  have htr : 2 * (k u : ℝ) ≤ (border g u.val).card := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_left htr hb]

omit [Fintype V] in
private theorem sum_over_parts {C : Finset (Finset V)} (r : ↥C)
    (f : Finset V → ℝ) :
    ∑ u ∈ univ.erase r, f u.val = ∑ B ∈ C.erase r.val, f B := by
  have hs : ∑ u : ↥C, f u.val = ∑ B ∈ C, f B := sum_attach C f
  rw [← add_sum_erase _ _ (mem_univ r), ← add_sum_erase _ _ r.property] at hs
  exact add_left_cancel hs

theorem Fits.price [Nonempty V] (hfit : Fits g w cap a b) (hj : Joins g univ univ)
    (he : EvenState g univ) (hw : ∀ v, 0 ≤ w v) (h0 : 0 ≤ a) (ha : a ≤ 1) (hb : 0 ≤ b)
    (D : Finset E) :
    let C := (clusters g D univ).parts
    ∃ R ∈ C, (∀ B ∈ C.erase R, ∑ v ∈ B, w v ≤ ∑ v ∈ univ \ B, w v) ∧
      2 * a * (∑ X : Finset E, cycleWeight g X *
        (((clusters g (X ∪ D) univ).parts.card : ℝ) - 1)) +
      (1 - a) * (∑ B ∈ C.erase R, min cap (∑ v ∈ B, w v)) ≤ b * (univ \ D).card := by
  intro C
  obtain ⟨hs,hf,heq⟩ := free_fibres g D
  obtain ⟨r,k,hr,hm,hk⟩ := levels he hw ha hb hfit D
  refine ⟨r.val,r.property,hm,?_⟩
  letI : Nonempty ↥C := ⟨r⟩
  have hu := projected_excess hs (cycle_law hj) (fun v u h => (hf v u).mp h) heq
  rw [cycle_average] at hu
  have hp := hu.trans (root_average hr)
  have ht : (∑ B ∈ C, ((border g B).card : ℝ)) ≤ 2 * ((univ \ D).card : ℝ) := by
    have hsum : (∑ B ∈ C, (border g B).card) ≤ 2 * (univ \ D).card := by
      simpa [C, show univ \ (univ \ D) = D by ext; simp] using
        border_sum_le (g := g) (univ \ D)
    exact_mod_cast hsum
  have ht' := (sum_le_sum_of_subset_of_nonneg (erase_subset r.val C)
    (f := fun B => ((border g B).card : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)).trans ht
  rw [← sum_over_parts r] at ht'
  rw [← sum_over_parts r (fun B => min cap (∑ v ∈ B, w v))]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*a)) le_rfl).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine (sum_le_sum (fun u hu => hk u (mem_erase.mp hu).1)).trans ?_
  rw [← sum_div,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ht' hb]

#print axioms Fits.price

end
end RailBridge.CycleMixture
