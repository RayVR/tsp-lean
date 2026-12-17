import SubtourMoments

namespace LiftedSubtour
open Finset FractionalCuts LiteralLifting

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {d : ℕ} {m : Finset (V × V) → ℝ}

private theorem cutWeight_sub (x y : V → V → ℝ) (C : Finset V) :
    cutWeight (fun u v => x u v - y u v) C = cutWeight x C - cutWeight y C := by
  unfold cutWeight crossWeight
  simp_rw [sum_sub_distrib]

/-- A base tight cut stays tight after each valid moment conditioning. -/
theorem Signed.tight (h : Signed d m) {C : Finset V} (hne : C.Nonempty)
    (hproper : C ≠ univ)
    (ht : cutWeight (fun u v => m {(u,v)}) C = 2)
    {S : Finset (V × V)} (hs : S.card ≤ d) :
    cutWeight (fun u v => m (insert (u,v) S)) C = 2 * m S := by
  induction S using Finset.induction_on with
  | empty =>
      simpa only [insert_empty_eq,h.normalized,mul_one] using ht
  | @insert e T he ih =>
      have hT : T.card ≤ d := (card_le_card (subset_insert e T)).trans hs
      have hbudget : T.card + [e].length ≤ d := by
        rw [List.length_singleton,← card_insert_of_not_mem he]
        exact hs
      have hpos := (h.positive (insert e T) hs).cut_lower hne hproper
      have hneg := (h.tests T [e] hbudget).cut_lower hne hproper
      have hbase := ih hT
      simp only [eval,List.sum_cons,List.sum_nil] at hneg
      have hneg' : 2 * (m T - m (insert e T)) ≤
          cutWeight (fun u v => m (insert (u,v) T) - m (insert (u,v) (insert e T))) C := by
        simpa only [insert_comm e] using hneg
      rw [cutWeight_sub] at hneg'
      linarith

omit [Fintype V] in
theorem crossWeight_union_right {x : V → V → ℝ} {A B C : Finset V}
    (hd : Disjoint B C) :
    crossWeight x A (B ∪ C) = crossWeight x A B + crossWeight x A C := by
  unfold crossWeight
  simp_rw [sum_union hd]
  exact sum_add_distrib

omit [Fintype V] in
theorem crossWeight_union_left {x : V → V → ℝ} {A B C : Finset V}
    (hd : Disjoint A B) :
    crossWeight x (A ∪ B) C = crossWeight x A C + crossWeight x B C := by
  unfold crossWeight
  rw [sum_union hd]

/-- Three disjoint sides of tight cuts have one conditioned unit between each pair. -/
theorem Signed.three_sides (h : Signed d m) {A B : Finset V}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hAB : Disjoint A B)
    (hproper : A ∪ B ≠ univ)
    (hA : cutWeight (fun u v => m {(u,v)}) A = 2)
    (hB : cutWeight (fun u v => m {(u,v)}) B = 2)
    (hU : cutWeight (fun u v => m {(u,v)}) (A ∪ B) = 2)
    {S : Finset (V × V)} (hs : S.card ≤ d) :
    let x := fun u v => m (insert (u,v) S)
    crossWeight x A B = m S ∧
      crossWeight x A (A ∪ B)ᶜ = m S ∧
      crossWeight x B (A ∪ B)ᶜ = m S := by
  intro x
  have hAproper : A ≠ univ := by
    intro heq
    obtain ⟨b,hb⟩ := hBne
    exact disjoint_left.mp hAB (heq.symm ▸ mem_univ b) hb
  have hBproper : B ≠ univ := by
    intro heq
    obtain ⟨a,ha⟩ := hAne
    exact disjoint_left.mp hAB ha (heq.symm ▸ mem_univ a)
  have htA := h.tight hAne hAproper hA hs
  have htB := h.tight hBne hBproper hB hs
  have htU := h.tight (hAne.mono subset_union_left) hproper hU hs
  have hx := h.positive S hs
  have hBc : Disjoint B (A ∪ B)ᶜ := disjoint_left.mpr fun v hv hc =>
    mem_compl.mp hc (mem_union_right A hv)
  have hAc : Disjoint A (A ∪ B)ᶜ := disjoint_left.mpr fun v hv hc =>
    mem_compl.mp hc (mem_union_left B hv)
  have hAcompl : Aᶜ = B ∪ (A ∪ B)ᶜ := by
    ext v
    simp only [mem_compl,mem_union]
    constructor
    · intro hv
      by_cases hb : v ∈ B
      · exact Or.inl hb
      · exact Or.inr (by simp [hv,hb])
    · rintro (hb|hv)
      · exact fun ha => disjoint_left.mp hAB ha hb
      · exact fun ha => hv (Or.inl ha)
  have hBcompl : Bᶜ = A ∪ (A ∪ B)ᶜ := by
    ext v
    simp only [mem_compl,mem_union]
    constructor
    · intro hv
      by_cases ha : v ∈ A
      · exact Or.inl ha
      · exact Or.inr (by simp [ha,hv])
    · rintro (ha|hv)
      · exact fun hb => disjoint_left.mp hAB ha hb
      · exact fun hb => hv (Or.inr hb)
  have heqA : cutWeight x A = crossWeight x A B + crossWeight x A (A ∪ B)ᶜ := by
    rw [cutWeight,hAcompl,crossWeight_union_right hBc]
  have heqB : cutWeight x B = crossWeight x A B + crossWeight x B (A ∪ B)ᶜ := by
    rw [cutWeight,hBcompl,crossWeight_union_right hAc,crossWeight_symm hx.symm]
  have heqU : cutWeight x (A ∪ B) =
      crossWeight x A (A ∪ B)ᶜ + crossWeight x B (A ∪ B)ᶜ := by
    rw [cutWeight,crossWeight_union_left hAB]
  dsimp only [x] at htA htB htU hx heqA heqB heqU ⊢
  refine ⟨?_,?_,?_⟩ <;> linarith

#print axioms Signed.tight
#print axioms crossWeight_symm
#print axioms Signed.three_sides

end LiftedSubtour
