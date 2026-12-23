import ManyPairs.RateCuts
import ManyPairs.LocalStars
import TerminalSearch.Transport

/-!
# Cuts with a charge of one per physical edge and two per connector
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical symmDiff
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] in
private theorem mark_disjoint (v : J → V) (M : J → Finset E)
    (hv : Function.Injective v) :
    ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j) := by
  intro i j hij hvij
  exact (hij (hv hvij)).elim

omit [Fintype V] in
private theorem lift_two_connectors
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v)
    (f : V ⊕ J → Bool) (A : Finset E) (j k : J) (hjk : j ≠ k)
    (h : (univ.filter fun e =>
      f (manySplit g v M e).1 ≠ f (manySplit g v M e).2) =
      insert (.inr j) (insert (.inr k) (A.image Sum.inl))) :
    (univ.filter fun e => f (.inl (g e).1) ≠ f (.inl (g e).2)) =
      A ∆ M j ∆ M k := by
  let hd := mark_disjoint v M hv
  have hconnector (l : J) :
      (f (.inl (v l)) ≠ f (.inr l)) ↔ l = j ∨ l = k := by
    have ht := congrArg (fun S : Finset (E ⊕ J) => Sum.inr l ∈ S) h
    simpa [manySplit, hjk] using ht
  have hvertex_eq (e : E) (u : V)
      (hj : ¬(v j = u ∧ e ∈ M j)) (hk : ¬(v k = u ∧ e ∈ M k)) :
      f (manySplitVertex v M e u) = f (.inl u) := by
    unfold manySplitVertex
    split
    · next hn =>
      have hs := (mem_filter.mp hn.choose_spec).2
      have hne : hn.choose ≠ j ∧ hn.choose ≠ k := by
        constructor
        · intro heq
          exact hj (heq ▸ hs)
        · intro heq
          exact hk (heq ▸ hs)
      have heq : f (.inl (v hn.choose)) = f (.inr hn.choose) :=
        not_ne_iff.mp ((hconnector hn.choose).not.mpr (by simpa using hne))
      simpa [hs.1] using heq.symm
    · rfl
  have hvertex_ne_j (e : E) (u : V) (hj : v j = u ∧ e ∈ M j) :
      f (manySplitVertex v M e u) ≠ f (.inl u) := by
    rw [(manySplitVertex_eq_inr_iff v M hd e u j).mpr hj]
    simpa [hj.1] using ((hconnector j).mpr (Or.inl rfl)).symm
  have hvertex_ne_k (e : E) (u : V) (hk : v k = u ∧ e ∈ M k) :
      f (manySplitVertex v M e u) ≠ f (.inl u) := by
    rw [(manySplitVertex_eq_inr_iff v M hd e u k).mpr hk]
    simpa [hk.1] using ((hconnector k).mpr (Or.inr rfl)).symm
  have flip_one (a a' b b' : Bool) (ha : a' ≠ a) (hb : b' = b) :
      (a ≠ b) ↔ ¬(a' ≠ b') := by
    revert a a' b b' ha hb
    decide
  have flip_right (a a' b b' : Bool) (ha : a' = a) (hb : b' ≠ b) :
      (a ≠ b) ↔ ¬(a' ≠ b') := by
    revert a a' b b' ha hb
    decide
  have flip_two (a a' b b' : Bool) (ha : a' ≠ a) (hb : b' ≠ b) :
      (a ≠ b) ↔ (a' ≠ b') := by
    revert a a' b b' ha hb
    decide
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_symmDiff]
  have hp :
      (f (manySplitVertex v M e (g e).1) ≠
        f (manySplitVertex v M e (g e).2)) ↔ e ∈ A := by
    have he := congrArg (fun S : Finset (E ⊕ J) => Sum.inl e ∈ S) h
    simpa [manySplit] using he
  by_cases hej : e ∈ M j <;> by_cases hek : e ∈ M k
  · have hsj := (hm j).1 hej
    have hsk := (hm k).1 hek
    rw [CycleMidpoint.star_iff hl] at hsj hsk
    rcases hsj with hsj | hsj <;> rcases hsk with hsk | hsk
    · exact (hjk (hv (hsj.symm.trans hsk))).elim
    · have hlft := hvertex_ne_j e (g e).1 ⟨hsj.symm, hej⟩
      have hrgt := hvertex_ne_k e (g e).2 ⟨hsk.symm, hek⟩
      simpa [hej, hek, hp] using flip_two _ _ _ _ hlft hrgt
    · have hlft := hvertex_ne_k e (g e).1 ⟨hsk.symm, hek⟩
      have hrgt := hvertex_ne_j e (g e).2 ⟨hsj.symm, hej⟩
      simpa [hej, hek, hp] using flip_two _ _ _ _ hlft hrgt
    · exact (hjk (hv (hsj.symm.trans hsk))).elim
  · have hs := (hm j).1 hej
    rw [CycleMidpoint.star_iff hl] at hs
    rcases hs with hs | hs
    · have hlft := hvertex_ne_j e (g e).1 ⟨hs.symm, hej⟩
      have hrgt := hvertex_eq e (g e).2
        (fun h => hl e (hs.trans h.1)) (fun h => hek h.2)
      simpa [hej, hek, hp] using flip_one _ _ _ _ hlft hrgt
    · have hlft := hvertex_eq e (g e).1
        (fun h => hl e (h.1.symm.trans hs.symm)) (fun h => hek h.2)
      have hrgt := hvertex_ne_j e (g e).2 ⟨hs.symm, hej⟩
      simpa [hej, hek, hp] using flip_right _ _ _ _ hlft hrgt
  · have hs := (hm k).1 hek
    rw [CycleMidpoint.star_iff hl] at hs
    rcases hs with hs | hs
    · have hlft := hvertex_ne_k e (g e).1 ⟨hs.symm, hek⟩
      have hrgt := hvertex_eq e (g e).2
        (fun h => hej h.2) (fun h => hl e (hs.trans h.1))
      simpa [hej, hek, hp] using flip_one _ _ _ _ hlft hrgt
    · have hlft := hvertex_eq e (g e).1
        (fun h => hej h.2) (fun h => hl e (h.1.symm.trans hs.symm))
      have hrgt := hvertex_ne_k e (g e).2 ⟨hs.symm, hek⟩
      simpa [hej, hek, hp] using flip_right _ _ _ _ hlft hrgt
  · have hlft := hvertex_eq e (g e).1 (fun h => hej h.2) (fun h => hek h.2)
    have hrgt := hvertex_eq e (g e).2 (fun h => hej h.2) (fun h => hek h.2)
    rw [hlft, hrgt] at hp
    simpa [hej, hek] using hp

omit [Fintype V] [DecidableEq V] in
private theorem even_symmDiff (A B : Finset E)
    (hA : Even A.card) (hB : Even B.card) : Even (A ∆ B).card := by
  have h := sum_symmDiff A B fun _ => (1 : ZMod 2)
  simpa only [sum_const, nsmul_eq_mul, mul_one,
    ZMod.eq_zero_iff_even.mpr hA, ZMod.eq_zero_iff_even.mpr hB,
    add_zero, ZMod.eq_zero_iff_even] using h

/-- A cut of charge less than six isolates one vertex or one half of a vertex. -/
theorem split_cut_or_star
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v) (f : V ⊕ J → Bool)
    (hf : PathSubtour.Nonconstant f) :
    let d := manySplit g v M
    let K := univ.filter (fun a => f (d a).1 ≠ f (d a).2)
    (6 ≤ ∑ a ∈ K, Sum.elim (fun _ => (1 : ℕ)) (fun _ => 2) a) ∨
      (∃ u : V ⊕ J, K = star d u) ∨
      (∃ x : V, K = (star g x).image Sum.inl) := by
  let d := manySplit g v M
  let K := univ.filter fun a => f (d a).1 ≠ f (d a).2
  let P := univ.filter fun e =>
    f (manySplitVertex v M e (g e).1) ≠
      f (manySplitVertex v M e (g e).2)
  let U := univ.filter fun j => f (.inl (v j)) ≠ f (.inr j)
  have hK : K = P.image Sum.inl ∪ U.image Sum.inr := by
    ext a
    rcases a with e | j <;> simp [K, P, U, d, manySplit]
  have hdis : Disjoint (P.image Sum.inl) (U.image Sum.inr) := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨e, he, hea⟩ := mem_image.mp ha
    obtain ⟨j, hj, hja⟩ := mem_image.mp hb
    exact Sum.noConfusion (hea.trans hja.symm)
  have hweight :
      (∑ a ∈ K, Sum.elim (fun _ => (1 : ℕ)) (fun _ => 2) a) =
        P.card + 2 * U.card := by
    rw [hK, sum_union hdis]
    simp [Nat.mul_comm]
  by_cases hlarge : 6 ≤ P.card + 2 * U.card
  · exact Or.inl (hweight.symm ▸ hlarge)
  right
  have hu : U.card ≤ 2 := by omega
  let C := univ.filter fun e => f (.inl (g e).1) ≠ f (.inl (g e).2)
  have hd := mark_disjoint v M hv
  by_cases hzero : U.card = 0
  · have hU : U = ∅ := card_eq_zero.mp hzero
    have hsupport :
        (univ.filter fun a =>
          f (manySplit g v M a).1 ≠ f (manySplit g v M a).2) =
          P.image Sum.inl := by
      simpa [K, d, hU] using hK
    have hC : C = P := by
      exact lift_no_connector v M f P hsupport
    have hconnector (j : J) : f (.inl (v j)) = f (.inr j) := by
      apply not_ne_iff.mp
      intro hj
      have : j ∈ U := mem_filter.mpr ⟨mem_univ _, hj⟩
      rw [hU] at this
      simp at this
    have hvertex (e : E) (x : V) :
        f (manySplitVertex v M e x) = f (.inl x) := by
      unfold manySplitVertex
      split
      · next hn =>
        have hs := (mem_filter.mp hn.choose_spec).2
        simpa [hs.1] using (hconnector hn.choose).symm
      · rfl
    have hcollapse (x : V ⊕ J) : f x = f (.inl (manyCollapse v x)) := by
      rcases x with x | j
      · rfl
      · simpa [manyCollapse] using (hconnector j).symm
    have hnon : PathSubtour.Nonconstant (fun x => f (.inl x)) := by
      obtain ⟨x, y, hxy⟩ := hf
      refine ⟨manyCollapse v x, manyCollapse v y, ?_⟩
      rw [hcollapse x, hcollapse y] at hxy
      exact hxy
    rcases cut_size_or_star h6 (fun x => f (.inl x)) hnon with hbig | ⟨x, hx⟩
    · have : 6 ≤ P.card := by
        rw [← hC]
        exact hbig
      omega
    · exact Or.inr ⟨x, by
        change K = (star g x).image Sum.inl
        rw [hK, hU, image_empty, union_empty, ← hC]
        exact congrArg (image Sum.inl) hx⟩
  have hpos : 0 < U.card := Nat.pos_of_ne_zero hzero
  by_cases hone : U.card = 1
  · obtain ⟨j, hU⟩ := card_eq_one.mp hone
    have hsupport :
        (univ.filter fun a =>
          f (manySplit g v M a).1 ≠ f (manySplit g v M a).2) =
          insert (.inr j) (P.image Sum.inl) := by
      change K = insert (.inr j) (P.image Sum.inl)
      rw [hK, hU, image_singleton]
      ext a
      simp [or_comm]
    have hC : C = P ∆ M j := by
      exact lift_one_connector hl v M hm hd f P j hsupport
    by_cases hc0 : C = ∅
    · have hP : P = M j := by
        rw [hc0] at hC
        exact symmDiff_eq_empty.mp hC.symm
      exact Or.inl ⟨.inr j, by
        change K = star (manySplit g v M) (.inr j)
        rw [hK, hU, image_singleton, hP, manySplit_mark_star hl v M hm hv j]
        ext a
        simp [or_comm]⟩
    have hnon : PathSubtour.Nonconstant (fun x => f (.inl x)) := by
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hc0
      exact ⟨(g e).1, (g e).2, (mem_filter.mp he).2⟩
    have hCsmall : C.card < 6 := by
      have hsub : C ⊆ P ∪ M j := by
        rw [hC]
        intro e he
        rcases mem_symmDiff.mp he with he | he <;> simp [he.1]
      calc
        C.card ≤ (P ∪ M j).card := card_le_card hsub
        _ ≤ P.card + (M j).card := card_union_le _ _
        _ < 6 := by rw [(hm j).2]; omega
    obtain ⟨x, hx⟩ :=
      (cut_size_or_star h6 (fun x => f (.inl x)) hnon).resolve_left (by
        change ¬6 ≤ C.card
        exact Nat.not_le_of_lt hCsmall)
    change C = star g x at hx
    have hxv : x = v j := by
      by_contra hxv
      have hinter := SixCuts.simple hg h6 hn x (v j) hxv
      have hP : P = C ∆ M j := by
        rw [hC, symmDiff_symmDiff_cancel_right]
      have hdis' : Disjoint (C \ M j) (M j \ C) := by
        exact disjoint_left.mpr fun _ he he' =>
          (mem_sdiff.mp he).2 (mem_sdiff.mp he').1
      have hcard := card_sdiff_add_card_inter C (M j)
      have hcard' := card_sdiff_add_card_inter (M j) C
      have hi : (C ∩ M j).card ≤ 1 := by
        rw [hx]
        apply (card_le_card ?_).trans hinter
        intro e he
        exact mem_inter.mpr ⟨(mem_inter.mp he).1, (hm j).1 (mem_inter.mp he).2⟩
      have hi' : (M j ∩ C).card = (C ∩ M j).card := by rw [inter_comm]
      have hpCard : P.card = (C \ M j).card + (M j \ C).card := by
        rw [hP, symmDiff_def]
        change (C \ M j ∪ M j \ C).card = _
        exact card_union_of_disjoint hdis'
      have hCcard : C.card = 4 := by rw [hx, hg.degree x]
      have hMcard : (M j).card = 2 := (hm j).2
      omega
    subst x
    have hP : P = star g (v j) \ M j := by
      ext e
      have hsub := (hm j).1
      have heq := congrArg (fun S : Finset E => e ∈ S) hC
      rw [hx] at heq
      simp only [mem_sdiff, mem_symmDiff] at heq ⊢
      by_cases heM : e ∈ M j
      · simp [heM, hsub heM] at heq ⊢
        exact heq
      · simp [heM] at heq ⊢
        exact heq.symm
    exact Or.inl ⟨.inl (v j), by
      change K = star (manySplit g v M) (.inl (v j))
      rw [hK, hU, image_singleton, hP, manySplit_other_star hl v M hv j]
      ext a
      simp [union_comm]⟩
  have htwo : U.card = 2 := by omega
  obtain ⟨j, k, hjk, hU⟩ := card_eq_two.mp htwo
  have hsupport :
      (univ.filter fun a =>
        f (manySplit g v M a).1 ≠ f (manySplit g v M a).2) =
        insert (.inr j) (insert (.inr k) (P.image Sum.inl)) := by
    change K = insert (.inr j) (insert (.inr k) (P.image Sum.inl))
    rw [hK, hU, image_insert, image_singleton]
    ext a
    simp [or_comm, or_left_comm, or_assoc]
  have hC : C = P ∆ M j ∆ M k :=
    lift_two_connectors hl v M hm hv f P j k hjk hsupport
  have hPsmall : P.card ≤ 1 := by omega
  have hCsmall : C.card < 6 := by
    have hsub : C ⊆ (P ∪ M j) ∪ M k := by
      rw [hC]
      intro e he
      rcases mem_symmDiff.mp he with he | he
      · rcases mem_symmDiff.mp he.1 with he' | he' <;> simp [he'.1]
      · simp [he.1]
    calc
      C.card ≤ ((P ∪ M j) ∪ M k).card := card_le_card hsub
      _ ≤ (P ∪ M j).card + (M k).card := card_union_le _ _
      _ ≤ P.card + (M j).card + (M k).card := Nat.add_le_add_right (card_union_le _ _) _
      _ < 6 := by rw [(hm j).2, (hm k).2]; omega
  have hshape : C = ∅ ∨ ∃ x, C = star g x := by
    by_cases hc0 : C = ∅
    · exact Or.inl hc0
    have hnon : PathSubtour.Nonconstant (fun x => f (.inl x)) := by
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hc0
      exact ⟨(g e).1, (g e).2, (mem_filter.mp he).2⟩
    exact Or.inr ((cut_size_or_star h6 _ hnon).resolve_left (by
      change ¬6 ≤ C.card
      exact Nat.not_le_of_lt hCsmall))
  have hCeven : Even C.card := by
    rcases hshape with hC0 | ⟨x, hx⟩
    · rw [hC0]
      exact Even.zero
    · rw [hx, hg.degree x]
      decide
  have hPform : P = C ∆ M k ∆ M j := by
    calc
      P = (P ∆ M j ∆ M k) ∆ M k ∆ M j := by simp
      _ = C ∆ M k ∆ M j := by rw [hC]
  have hPeven : Even P.card := by
    rw [hPform]
    exact even_symmDiff _ _ (even_symmDiff _ _ hCeven (by rw [(hm k).2]; decide))
      (by rw [(hm j).2]; decide)
  have hP0 : P = ∅ := by
    apply card_eq_zero.mp
    obtain ⟨q, hq⟩ := hPeven
    omega
  rcases hshape with hC0 | ⟨x, hx⟩
  · rw [hP0] at hC
    have hC' : C = M j ∆ M k := by
      ext e
      rw [hC]
      simp [mem_symmDiff]
    have heq : M j ∆ M k = ∅ := hC0 ▸ hC'.symm
    have hmk : M j = M k := symmDiff_eq_empty.mp heq
    have hboth : M j ⊆ star g (v j) ∩ star g (v k) :=
      subset_inter (hm j).1 (hmk ▸ (hm k).1)
    have hs := SixCuts.simple hg h6 hn (v j) (v k) (fun h => hjk (hv h))
    have := (card_le_card hboth).trans hs
    rw [(hm j).2] at this
    omega
  · rw [hP0] at hC
    have hC' : C = M j ∆ M k := by
      ext e
      rw [hC]
      simp [mem_symmDiff]
    have hsymm : M j ∆ M k = C := hC'.symm
    have hcard : (M j ∆ M k).card = 4 := by rw [hsymm, hx, hg.degree x]
    have hdis' : Disjoint (M j \ M k) (M k \ M j) := by
      exact disjoint_left.mpr fun _ he he' =>
        (mem_sdiff.mp he).2 (mem_sdiff.mp he').1
    have hjcard := card_sdiff_add_card_inter (M j) (M k)
    have hkcard := card_sdiff_add_card_inter (M k) (M j)
    have hinter : (M j ∩ M k).card = (M k ∩ M j).card := by rw [inter_comm]
    rw [symmDiff_def] at hcard
    change (M j \ M k ∪ M k \ M j).card = 4 at hcard
    rw [card_union_of_disjoint hdis'] at hcard
    have hjSize : (M j).card = 2 := (hm j).2
    have hkSize : (M k).card = 2 := (hm k).2
    have hi0 : M j ∩ M k = ∅ := by
      apply card_eq_zero.mp
      omega
    have hjsub : M j ⊆ C := by
      intro e he
      rw [← hsymm]
      exact mem_symmDiff.mpr (Or.inl ⟨he, fun hek => by
        have : e ∈ M j ∩ M k := mem_inter.mpr ⟨he, hek⟩
        rw [hi0] at this
        simp at this⟩)
    have hksub : M k ⊆ C := by
      intro e he
      rw [← hsymm]
      exact mem_symmDiff.mpr (Or.inr ⟨he, fun hej => by
        have : e ∈ M j ∩ M k := mem_inter.mpr ⟨hej, he⟩
        rw [hi0] at this
        simp at this⟩)
    have hxj : x = v j := by
      by_contra hne
      have hboth : M j ⊆ star g (v j) ∩ star g x :=
        subset_inter (hm j).1 (hx ▸ hjsub)
      have hs := SixCuts.simple hg h6 hn (v j) x (Ne.symm hne)
      have := (card_le_card hboth).trans hs
      rw [(hm j).2] at this
      omega
    have hxk : x = v k := by
      by_contra hne
      have hboth : M k ⊆ star g (v k) ∩ star g x :=
        subset_inter (hm k).1 (hx ▸ hksub)
      have hs := SixCuts.simple hg h6 hn (v k) x (Ne.symm hne)
      have := (card_le_card hboth).trans hs
      rw [(hm k).2] at this
      omega
    exact (hjk (hv (hxj.symm.trans hxk))).elim

#print axioms split_cut_or_star

end
end RailBridge.Paired
