import CutObjectives
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# A laminar spanning family of tight cuts

A maximal laminar family spans all tight cut equations on the support of a
Held–Karp point.
-/

namespace FractionalCuts

open Finset CutObjectives

variable {V : Type*} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

private def Crosses (S T : Finset V) : Prop :=
  ¬ Disjoint S T ∧ ¬ S ⊆ T ∧ ¬ T ⊆ S

omit [Fintype V] [DecidableEq V] in
private theorem crosses_symm {S T : Finset V} : Crosses S T ↔ Crosses T S := by
  simp only [Crosses, disjoint_comm]
  tauto

omit [Fintype V] in
private theorem not_crosses_iff {S T : Finset V} :
    ¬ Crosses S T ↔ Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
  simp only [Crosses]
  tauto

private theorem uncross_tight {x : V → V → ℝ} (hx : SubtourFeasible x)
    {S T : Finset V} (hS : IsTightCut x S) (hT : IsTightCut x T)
    (hcross : Crosses S T) :
    IsTightCut x (S \ T) ∧ IsTightCut x (T \ S) ∧
      crossWeight x (S ∩ T) (S ∪ T)ᶜ = 0 := by
  obtain ⟨_, hSnT, hTnS⟩ := hcross
  obtain ⟨a, haS, haT⟩ := not_subset.mp hSnT
  obtain ⟨b, hbT, hbS⟩ := not_subset.mp hTnS
  have hAne : (S \ T).Nonempty := ⟨a, mem_sdiff.mpr ⟨haS, haT⟩⟩
  have hBne : (T \ S).Nonempty := ⟨b, mem_sdiff.mpr ⟨hbT, hbS⟩⟩
  have hAproper : S \ T ≠ univ := by
    intro h
    have : b ∈ S \ T := h.symm ▸ mem_univ b
    exact (mem_sdiff.mp this).2 hbT
  have hBproper : T \ S ≠ univ := by
    intro h
    have : a ∈ T \ S := h.symm ▸ mem_univ a
    exact (mem_sdiff.mp this).2 haS
  have hAlo := hx.subtour (S \ T) hAne hAproper
  have hBlo := hx.subtour (T \ S) hBne hBproper
  have hnonneg : 0 ≤ crossWeight x (S ∩ T) (S ∪ T)ᶜ := by
    unfold crossWeight
    exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hx.nonneg u v
  have hid := posimodularity hx.symm S T
  refine ⟨⟨hAne, hAproper, ?_⟩, ⟨hBne, hBproper, ?_⟩, ?_⟩ <;>
    linarith [hS.2.2, hT.2.2]

private theorem zero_on_block {x : V → V → ℝ}
    (hx : SubtourFeasible x) {A B : Finset V} (hzero : crossWeight x A B = 0) :
    ∀ u ∈ A, ∀ v ∈ B, x u v = 0 := by
    intro u hu v hv
    have hle : x u v ≤ crossWeight x A B := by
      unfold crossWeight
      calc
        x u v ≤ ∑ w ∈ B, x u w :=
          single_le_sum (fun w _ ↦ hx.nonneg u w) hv
        _ ≤ ∑ q ∈ A, ∑ w ∈ B, x q w :=
          single_le_sum (fun q _ ↦ sum_nonneg fun w _ ↦ hx.nonneg q w) hu
    linarith [hx.nonneg u v]

/-- Replace two tight cuts by their differences. The sum of their prices
stays the same on every edge of the support. -/
theorem tight_difference_cost {x : V → V → ℝ} (hx : SubtourFeasible x)
    {S T : Finset V} (hS : IsTightCut x S) (hT : IsTightCut x T)
    (hd : ¬Disjoint S T) (hs : ¬ S ⊆ T) (ht : ¬ T ⊆ S) :
    IsTightCut x (S \ T) ∧ IsTightCut x (T \ S) ∧
      ∀ i j, x i j ≠ 0 → delta S i j + delta T i j =
        delta (S \ T) i j + delta (T \ S) i j := by
  obtain ⟨hA, hB, hz⟩ := uncross_tight hx hS hT ⟨hd, hs, ht⟩
  refine ⟨hA, hB, ?_⟩
  intro i j hij
  have hf : ¬(i ∈ S ∧ i ∈ T ∧ j ∉ S ∧ j ∉ T) :=
    fun ⟨hi, hi', hj, hj'⟩ => hij (zero_on_block hx hz i (by simp [hi,hi']) j (by simp [hj,hj']))
  have hr : ¬(j ∈ S ∧ j ∈ T ∧ i ∉ S ∧ i ∉ T) :=
    fun ⟨hj, hj', hi, hi'⟩ => hij ((hx.symm i j).trans
      (zero_on_block hx hz j (by simp [hj,hj']) i (by simp [hi,hi'])))
  by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> by_cases d : j ∈ S <;>
    by_cases e : j ∈ T <;> simp [delta,a,b,d,e] at hf hr ⊢

private theorem crossWeight_zero_of_support {x y : V → V → ℝ}
    (hx : SubtourFeasible x) (hsupp : ∀ u v, x u v = 0 → y u v = 0)
    {A B : Finset V} (hzero : crossWeight x A B = 0) :
    crossWeight y A B = 0 := by
  have hedge := zero_on_block hx hzero
  unfold crossWeight
  apply sum_eq_zero
  intro u hu
  apply sum_eq_zero
  intro v hv
  exact hsupp u v (hedge u hu v hv)

omit [Fintype V] in
private theorem crosses_sdiff_left_subset {L : Finset (Finset V)} {S T : Finset V}
    (hL : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hT : T ∈ L) (hST : Crosses S T) :
    L.filter (Crosses (S \ T)) ⊆ (L.filter (Crosses S)).erase T := by
  classical
  intro Q hQ
  have hQL := (mem_filter.mp hQ).1
  have hAQ := (mem_filter.mp hQ).2
  have hQT := hL Q hQL T hT
  have hQS : Crosses S Q := by
    rcases hQT with hdis | hsub | hsup
    · refine ⟨?_, ?_, ?_⟩
      · exact fun hd ↦ hAQ.1 (hd.mono_left (sdiff_subset.trans subset_rfl))
      · intro hSQ
        apply hST.1
        exact disjoint_left.mpr fun q hqS hqT ↦
          disjoint_left.mp hdis (hSQ hqS) hqT
      · intro hQS
        apply hAQ.2.2
        intro q hq
        exact mem_sdiff.mpr ⟨hQS hq, fun hqT ↦ disjoint_left.mp hdis hq hqT⟩
    · exact (hAQ.1 (sdiff_disjoint.mono_right hsub)).elim
    · refine ⟨?_, ?_, ?_⟩
      · exact fun hd ↦ hAQ.1 (hd.mono_left sdiff_subset)
      · intro hSQ
        exact hAQ.2.1 (sdiff_subset.trans hSQ)
      · intro hQS
        exact hST.2.2 (hsup.trans hQS)
  apply mem_erase.mpr
  refine ⟨?_, mem_filter.mpr ⟨hQL, hQS⟩⟩
  intro hQT_eq
  subst Q
  exact hAQ.1 sdiff_disjoint

omit [Fintype V] in
private theorem crosses_sdiff_right_subset {L : Finset (Finset V)} {S T : Finset V}
    (hL : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hT : T ∈ L) (hST : Crosses S T) :
    L.filter (Crosses (T \ S)) ⊆ (L.filter (Crosses S)).erase T := by
  classical
  intro Q hQ
  have hQL := (mem_filter.mp hQ).1
  have hBQ := (mem_filter.mp hQ).2
  have hQT := hL Q hQL T hT
  have hQS : Crosses S Q := by
    rcases hQT with hdis | hsub | hsup
    · exact (hBQ.1 (hdis.symm.mono_left sdiff_subset)).elim
    · refine ⟨?_, ?_, ?_⟩
      · intro hd
        obtain ⟨q, hqQ, hqB⟩ := not_subset.mp hBQ.2.2
        have hqT := hsub hqQ
        have hqS : q ∈ S := by
          by_contra hn
          exact hqB (mem_sdiff.mpr ⟨hqT, hn⟩)
        exact disjoint_left.mp hd hqS hqQ
      · intro hSQ
        exact hST.2.1 (hSQ.trans hsub)
      · intro hQS
        apply hBQ.1
        exact disjoint_left.mpr fun q hqB hqQ ↦ (mem_sdiff.mp hqB).2 (hQS hqQ)
    · exact (hBQ.2.1 (sdiff_subset.trans hsup)).elim
  apply mem_erase.mpr
  refine ⟨?_, mem_filter.mpr ⟨hQL, hQS⟩⟩
  intro hQT_eq
  subst Q
  exact hBQ.2.1 sdiff_subset

/-- A laminar family of tight cuts spans each tight cut equation on the
support of a feasible Held–Karp point. -/
theorem exists_laminar_tight_span {x : V → V → ℝ} (hx : SubtourFeasible x) :
    ∃ L : Finset (Finset V),
      (∀ S ∈ L, IsTightCut x S) ∧
      (∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
      ∀ y : V → V → ℝ,
        (∀ u v, y u v = y v u) →
        (∀ u v, x u v = 0 → y u v = 0) →
        (∀ S ∈ L, cutWeight y S = 0) →
        ∀ S, IsTightCut x S → cutWeight y S = 0 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
      refine ⟨∅, by simp, by simp, ?_⟩
      intro y _ _ _ S hS
      have hEmpty : S = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro v _
        exact hV.false v
      exact (hS.1.ne_empty hEmpty).elim
  | inr hV =>
    let r : V := Classical.choice hV
    let F := univ.powerset.filter fun S ↦ IsTightCut x S ∧ r ∉ S
    let C := F.powerset.filter fun L ↦
      ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S
    have hCne : C.Nonempty := by
      refine ⟨∅, ?_⟩
      simp [C]
    let sizes := C.image card
    have hsizes : sizes.Nonempty := hCne.image card
    let n := sizes.max' hsizes
    have hnmem : n ∈ sizes := max'_mem sizes hsizes
    obtain ⟨L, hLC, hLn⟩ := mem_image.mp hnmem
    have hLprop := (mem_filter.mp hLC).2
    have hLsubF := mem_powerset.mp (mem_filter.mp hLC).1
    have hmax : ∀ K ∈ C, K.card ≤ L.card := by
      intro K hKC
      rw [hLn]
      exact le_max' sizes K.card (mem_image.mpr ⟨K, hKC, rfl⟩)
    refine ⟨L, ?_, hLprop, ?_⟩
    · intro S hSL
      exact (mem_filter.mp (hLsubF hSL)).2.1
    intro y hy hsupp hyL
    have horiented : ∀ S, IsTightCut x S → r ∉ S → cutWeight y S = 0 := by
      intro S hS hrS
      generalize hn : (L.filter (Crosses S)).card = q
      induction q using Nat.strong_induction_on generalizing S with
      | h q ih =>
        have hSF : S ∈ F := by
          apply mem_filter.mpr
          exact ⟨mem_powerset.mpr (subset_univ S), hS, hrS⟩
        by_cases hSL : S ∈ L
        · exact hyL S hSL
        have hcross : ∃ T ∈ L, Crosses S T := by
          by_contra hnone
          push_neg at hnone
          let K := insert S L
          have hKprop : ∀ A ∈ K, ∀ B ∈ K,
              Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
            intro A hAK B hBK
            rcases mem_insert.mp hAK with rfl | hAL
            · rcases mem_insert.mp hBK with rfl | hBL
              · exact Or.inr (Or.inl subset_rfl)
              · exact not_crosses_iff.mp (hnone B hBL)
            · rcases mem_insert.mp hBK with rfl | hBL
              · rcases not_crosses_iff.mp (hnone A hAL) with h | h | h
                · exact Or.inl h.symm
                · exact Or.inr (Or.inr h)
                · exact Or.inr (Or.inl h)
              · exact hLprop A hAL B hBL
          have hKC : K ∈ C := by
            apply mem_filter.mpr
            refine ⟨mem_powerset.mpr ?_, hKprop⟩
            exact insert_subset hSF hLsubF
          have hle := hmax K hKC
          rw [card_insert_of_not_mem hSL] at hle
          omega
        obtain ⟨T, hTL, hST⟩ := hcross
        have hTF := hLsubF hTL
        have hTtight := (mem_filter.mp hTF).2.1
        have hrT := (mem_filter.mp hTF).2.2
        obtain ⟨hA, hB, hzero⟩ := uncross_tight hx hS hTtight hST
        have hrA : r ∉ S \ T := fun h ↦ hrS (mem_sdiff.mp h).1
        have hrB : r ∉ T \ S := fun h ↦ hrT (mem_sdiff.mp h).1
        have hTfilter : T ∈ L.filter (Crosses S) := mem_filter.mpr ⟨hTL, hST⟩
        have herase : ((L.filter (Crosses S)).erase T).card <
            (L.filter (Crosses S)).card := card_erase_lt_of_mem hTfilter
        have hAlt : (L.filter (Crosses (S \ T))).card < q := by
          rw [← hn]
          exact (card_le_card (crosses_sdiff_left_subset hLprop hTL hST)).trans_lt herase
        have hBlt : (L.filter (Crosses (T \ S))).card < q := by
          rw [← hn]
          exact (card_le_card (crosses_sdiff_right_subset hLprop hTL hST)).trans_lt herase
        have hyA := ih _ hAlt (S \ T) hA hrA rfl
        have hyB := ih _ hBlt (T \ S) hB hrB rfl
        have hyT := hyL T hTL
        have hyzero := crossWeight_zero_of_support hx hsupp hzero
        have hid := posimodularity hy S T
        rw [hyzero] at hid
        linarith
    intro S hS
    by_cases hrS : r ∈ S
    · have hSc := isTightCut_compl hx.symm hS
      have hrSc : r ∉ Sᶜ := by simp [hrS]
      rw [← cutWeight_compl hy S]
      exact horiented Sᶜ hSc hrSc
    · exact horiented S hS hrS

#print axioms exists_laminar_tight_span

end FractionalCuts
