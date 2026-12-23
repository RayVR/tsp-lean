import ManyPairs.Spanning
import FreeCorrection

/-!
# Contract edges outside the price test

Keep each edge between distinct components. Its label and both its prices survive.
Lift the walk and adjust parity with edges inside the components.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Contract free edges and keep a connected search set in the quotient. -/
theorem contracted_search_cost (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (P : Finset E) (A : Finset E) (ha : Connected g A) (w z : E → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hw : ∀ e, 0 ≤ w e) (hz : ∀ e ∈ A, 0 ≤ z e)
    (hlo : ∀ e ∈ P, (if e ∈ A then b else 2 * b) ≤ w e + z e)
    (hhi : ∀ e ∈ P, e ∈ A → 2 * w e ≤ 2 * b + z e ∨ ∃ d ∈ A, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X ∩ P, w e) + 2 * ∑ e ∈ F ∩ P, w e) +
        (if Connected g (univ \ P) then 0 else 2*b) ≤
      2 * (∑ e ∈ P, w e) + ∑ e ∈ P, z e := by
  classical
  have hpaid (e : E) (he : e ∈ P) : 0 ≤ 2 * w e + z e := by
    have := hlo e he
    split at this <;> linarith only [this,hw e,hb]
  by_cases hfree : Connected g (univ \ P)
  · refine ⟨∅, univ \ P, ?_, ?_, ?_⟩
    · intro f
      simp
    · simpa using hfree
    · have h0 : (univ \ P) ∩ P = ∅ := by ext; simp
      simp only [hfree,if_true,empty_inter,sum_empty,h0,mul_zero,add_zero]
      rw [mul_sum, ← sum_add_distrib]
      exact sum_nonneg hpaid
  let T : Finset E := univ \ P
  let C := clusters g T univ
  let Q := ↑C.parts
  let comp : V → Q := fun v ↦ ⟨C.part v, C.part_mem.mpr (mem_univ v)⟩
  let BP : Finset E := univ.filter fun e ↦ e ∈ P ∧ comp (g e).1 ≠ comp (g e).2
  let B := ↑BP
  let a : B → Q × Q := fun e ↦ (comp (g e.1).1, comp (g e.1).2)
  have hTcomp (e : E) (he : e ∈ T) : comp (g e).1 = comp (g e).2 := by
    apply Subtype.ext
    apply C.part_eq_of_mem (C.part_mem.mpr (mem_univ _))
    rw [mem_part]
    refine ⟨mem_univ _, mem_univ _, fun f hf ↦ ?_⟩
    exact (hf e (mem_inter.mpr ⟨he, mem_inside.mpr ⟨mem_univ _, mem_univ _⟩⟩)).symm
  have hcomp_paths {v w : V} (h : comp v = comp w) : (paths g T univ).r v w := by
    have hw : w ∈ C.part v := by
      change w ∈ (comp v).1
      rw [h]
      exact C.mem_part_self.mpr (mem_univ w)
    exact (mem_part.mp hw).2.2
  letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp fun hsub ↦ hfree (by
    intro f hf v w
    apply hcomp_paths (Subsingleton.elim (comp v) (comp w))
    intro e he
    exact hf e (mem_inter.mp he).1)
  have ha_loopless (e : B) : (a e).1 ≠ (a e).2 := (mem_filter.mp e.2).2.2
  have hboundary (f : Q → Bool) : boundary a f = boundary g (f ∘ comp) := by
    unfold boundary
    change (∑ e : ↑BP, jump (f (comp (g e.1).1)) (f (comp (g e.1).2))) = _
    calc
      _ = ∑ e ∈ BP, jump (f (comp (g e).1)) (f (comp (g e).2)) :=
        Finset.sum_coe_sort BP _
      _ = ∑ e : E, jump (f (comp (g e).1)) (f (comp (g e).2)) := by
        change (∑ e ∈ univ.filter (fun e : E ↦ e ∈ P ∧
            comp (g e).1 ≠ comp (g e).2),
          jump (f (comp (g e).1)) (f (comp (g e).2))) = _
        rw [sum_filter]
        apply sum_congr rfl
        intro e _
        by_cases heP : e ∈ P
        · by_cases heq : comp (g e).1 = comp (g e).2
          · simp [heP, heq, jump]
          · simp [heP, heq]
        · have heT : e ∈ T := by simp [T, heP]
          have heq := hTcomp e heT
          simp [heP, heq, jump]
      _ = _ := by rfl
  have hrep (q : Q) : ∃ v, comp v = q := by
    rcases C.nonempty_of_mem_parts q.2 with ⟨v, hv⟩
    exact ⟨v, Subtype.ext (C.part_eq_of_mem q.2 hv)⟩
  let rep : Q → V := fun q ↦ Classical.choose (hrep q)
  have hrep_comp (q : Q) : comp (rep q) = q := Classical.choose_spec (hrep q)
  have ha_cut (f : Q → Bool) (hf : PathSubtour.Nonconstant f) :
      4 ≤ boundary a f := by
    apply hboundary f ▸ hc (f ∘ comp)
    obtain ⟨q, r, hqr⟩ := hf
    exact ⟨rep q,rep r,by simpa only [Function.comp_apply,hrep_comp] using hqr⟩
  let Aq : Finset B := univ.filter fun e => e.val ∈ A
  have hAq : Connected a Aq := by
    intro f hf q s
    have hedge (e : E) (heA : e ∈ A) :
        (f ∘ comp) (g e).1 = (f ∘ comp) (g e).2 := by
      by_cases heq : comp (g e).1 = comp (g e).2
      · exact congrArg f heq
      have heP : e ∈ P := by
        refine Classical.byContradiction fun heP => ?_
        exact heq (hTcomp e (by simp [T, heP]))
      let d : B := ⟨e, mem_filter.mpr ⟨mem_univ _, heP, heq⟩⟩
      exact hf d (by simp [Aq, d, heA])
    have heq := ha (f ∘ comp) hedge (rep q) (rep s)
    simpa only [Function.comp_apply, hrep_comp] using heq
  have hi (e : B) (heAq : e ∈ Aq) : 2 * w e.val ≤ 2 * b + z e.val ∨
      ∃ d ∈ Aq, d ≠ e ∧ (a d = a e ∨ a d = (a e).swap) := by
    have heA : e.val ∈ A := by simpa only [Aq, mem_filter, mem_univ, true_and] using heAq
    rcases hhi e.val (mem_filter.mp e.property).2.1 heA with hk|⟨d,hdA,hde,hd⟩
    · exact Or.inl hk
    have hne : comp (g d).1 ≠ comp (g d).2 := by
      rcases hd with hd|hd
      · rw [hd]
        exact ha_loopless e
      rw [hd]
      exact Ne.symm (ha_loopless e)
    have hdp : d ∈ P := by
      refine Classical.byContradiction fun hdP => ?_
      exact hne (hTcomp d (by simp [T,hdP]))
    let d' : B := ⟨d,mem_filter.mpr ⟨mem_univ _,hdp,hne⟩⟩
    refine Or.inr ⟨d', by simp [Aq, d', hdA],
      fun eq => hde (congrArg Subtype.val eq),?_⟩
    rcases hd with hd|hd
    · left
      simp [a,d',hd]
    right
    simp [a,d',hd]
  obtain ⟨Xq,Fq,hXq,hconnq,hcostq⟩ :=
    mincut_search_cost a ha_loopless ha_cut Aq hAq
      (fun e => w e.val) (fun e => z e.val) hb (fun e he => hz _ (mem_filter.mp he).2)
      (fun e he => by
        have hh := hlo e.val (mem_filter.mp e.property).2.1
        have heA : e.val ∉ A := by simpa [Aq] using he
        simpa only [heA,if_false] using hh)
      (by
        intro v
        apply le_trans (b := 0) _ (by decide)
        simp only [nonpos_iff_eq_zero,card_eq_zero,filter_eq_empty_iff]
        intro e he
        have heA : e.val ∈ A := by simpa [Aq] using (mem_inter.mp he).2
        have hh := hlo e.val (mem_filter.mp e.property).2.1
        exact not_lt.mpr (by simpa [heA] using hh)) hi
  let R : Finset E := Xq.image fun e ↦ e.1
  let K : Finset E := Fq.image fun e ↦ e.1
  have hRsub : R ⊆ P := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp d.2).2.1
  have hKsub : K ⊆ P := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp d.2).2.1
  have hRT : Disjoint R T := by
    rw [disjoint_left]
    intro e heR heT
    exact (mem_sdiff.mp heT).2 (hRsub heR)
  have hcut_even (U : Finset V) (hTU : T ∩ border g U = ∅) :
      Even (R ∩ border g U).card := by
    have hconst (e : E) (he : e ∈ T) : (g e).1 ∈ U ↔ (g e).2 ∈ U := by
      refine Classical.byContradiction fun hn => ?_
      have hi : e ∈ T ∩ border g U := mem_inter.mpr ⟨he,mem_border.mpr hn⟩
      rw [hTU] at hi
      exact not_mem_empty _ hi
    have hpart_const {v w : V} (hvw : comp v = comp w) :
        decide (v ∈ U) = decide (w ∈ U) := by
      apply hcomp_paths hvw (fun z ↦ decide (z ∈ U))
      intro e he
      simp [hconst e (mem_inter.mp he).1]
    let S : Finset Q := univ.filter fun q ↦ rep q ∈ U
    have hmem (v : V) : comp v ∈ S ↔ v ∈ U := by
      simp only [S, mem_filter, mem_univ, true_and]
      have heq := hpart_const (hrep_comp (comp v))
      simpa using heq
    have hcard : (Xq ∩ border a S).card = (R ∩ border g U).card := by
      refine card_bij (fun e _ => e.val) ?_ ?_ ?_
      · intro e he
        obtain ⟨heX,heB⟩ := mem_inter.mp he
        refine mem_inter.mpr ⟨mem_image.mpr ⟨e,heX,rfl⟩,?_⟩
        simpa only [mem_border,a,hmem] using heB
      · exact fun _ _ _ _ heq => Subtype.ext heq
      intro e he
      obtain ⟨heR,heB⟩ := mem_inter.mp he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp heR
      exact ⟨d,mem_inter.mpr ⟨hd,by simpa only [mem_border,a,hmem] using heB⟩,rfl⟩
    rw [← hcard]
    exact even_inter_border hXq S
  obtain ⟨Y, hRY, hYsub, hYeven⟩ := free_correction R T hRT hcut_even
  refine ⟨Y, K ∪ T, hYeven, ?_, ?_⟩
  · intro f hf v w
    have hfT (e : E) (he : e ∈ T) : f (g e).1 = f (g e).2 :=
      hf e (mem_union_right _ (mem_union_right _ he))
    have hfcomp {z t : V} (hzt : comp z = comp t) : f z = f t :=
      hcomp_paths hzt f fun e he ↦ hfT e (mem_inter.mp he).1
    let fq : Q → Bool := fun q ↦ f (rep q)
    have hfa (d : B) (hd : d ∈ Xq ∪ Fq) : fq (a d).1 = fq (a d).2 := by
      have hleft : fq (comp (g d.1).1) = f (g d.1).1 :=
        hfcomp (hrep_comp (comp (g d.1).1))
      have hright : fq (comp (g d.1).2) = f (g d.1).2 :=
        hfcomp (hrep_comp (comp (g d.1).2))
      rw [hleft, hright]
      rcases mem_union.mp hd with hdX | hdF
      · apply hf d.1
        apply mem_union_left
        exact hRY (mem_image.mpr ⟨d, hdX, rfl⟩)
      · exact hf d.1 (mem_union_right _ (mem_union_left _
          (mem_image.mpr ⟨d, hdF, rfl⟩)))
    have hq := hconnq fq hfa (comp v) (comp w)
    have hv : f v = fq (comp v) := hfcomp (hrep_comp (comp v)).symm
    have hw : f w = fq (comp w) := hfcomp (hrep_comp (comp w)).symm
    exact hv.trans (hq.trans hw.symm)
  · have hYpaid : Y ∩ P = R := by
      apply Subset.antisymm
      · intro e he
        have heY := hYsub (mem_inter.mp he).1
        rcases mem_union.mp heY with heR | heT
        · exact heR
        · exact False.elim ((mem_sdiff.mp heT).2 (mem_inter.mp he).2)
      · intro e he
        exact mem_inter.mpr ⟨hRY he, hRsub he⟩
    have hKpaid : (K ∪ T) ∩ P = K := by
      apply Subset.antisymm
      · intro e he
        rcases mem_union.mp (mem_inter.mp he).1 with heK | heT
        · exact heK
        · exact False.elim ((mem_sdiff.mp heT).2 (mem_inter.mp he).2)
      · intro e he
        exact mem_inter.mpr ⟨mem_union_left _ he, hKsub he⟩
    rw [hYpaid,hKpaid,if_neg hfree]
    unfold R K
    rw [sum_image Subtype.val_injective.injOn,sum_image Subtype.val_injective.injOn]
    refine hcostq.trans ?_
    rw [Finset.sum_coe_sort BP w, Finset.sum_coe_sort BP z,
      mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum_of_subset_of_nonneg (fun _ he => (mem_filter.mp he).2.1)
      (fun e he _ => hpaid e he)

#print axioms contracted_search_cost

/-- Measure only the edges of P. An edge above the base price can have a parallel copy.
Two units of the base price remain if every connected walk must use P. -/
theorem contracted_cost (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (P : Finset E) (w z : E → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hw : ∀ e, 0 ≤ w e) (hz : ∀ e, 0 ≤ z e)
    (hlo : ∀ e ∈ P, b ≤ w e + z e)
    (hhi : ∀ e ∈ P, 2 * w e ≤ 2 * b + z e ∨ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X ∩ P, w e) + 2 * ∑ e ∈ F ∩ P, w e) +
        (if Connected g (univ \ P) then 0 else 2*b) ≤
      2 * (∑ e ∈ P, w e) + ∑ e ∈ P, z e := by
  refine contracted_search_cost hc P univ (connected_of_four_cuts hc) w z hb hw
    (fun e _ => hz e) (fun e he => by simpa using hlo e he) ?_
  intro e he _
  simpa using hhi e he

#print axioms contracted_cost

/-- Every fixed subset of edges has a connected even walk with at most
two thirds of its size in traversals. The walk can depend on the subset. -/
theorem binary_price (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (P : Finset E) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((X ∩ P).card + 2 * (F ∩ P).card) + (if P.Nonempty then 2 else 0) ≤ 2 * P.card := by
  obtain ⟨X,F,he,ht,hw⟩ :=
    contracted_cost hc P (fun _ => 1) (fun _ => 0) (b := 1) (by norm_num)
      (fun _ => by norm_num) (fun _ => le_rfl) (fun _ _ => by norm_num)
      (fun _ _ => Or.inl (by norm_num))
  by_cases h : Connected g (univ \ P)
  · refine ⟨∅,univ \ P,fun _ => by simp,by simpa using h,?_⟩
    have hs : (univ \ P) ∩ P = ∅ := by ext; simp
    rw [empty_inter,hs,card_empty]
    split
    · next hp => have := card_pos.mpr hp; omega
    omega
  refine ⟨X,F,he,ht,?_⟩
  simp only [if_neg h,sum_const,nsmul_eq_mul,mul_one,mul_zero,add_zero] at hw
  have h' : 3 * ((X ∩ P).card + 2 * (F ∩ P).card) + 2 ≤ 2 * P.card := by exact_mod_cast hw
  split <;> omega

#print axioms binary_price

end
end RailBridge.Paired
