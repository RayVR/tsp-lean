import BipartitePins

/-!
# Order of bipartite pin systems

In a bipartite pin system, the two sides of the 4-regular bipartite multigraph
have equal size `m`, with `2 * m = |I| + 1`.
The `LongCuts` condition prevents parallel edges when there is more than one child.
Thus the four root pins meet four different children, and `4 ≤ m`.
The same condition prevents 4-cycles through the root vertex.
Thus the four root neighbors have twelve different non-root neighbors,
and `25 ≤ |I|`.
-/

namespace CutParityLaw

open Finset

noncomputable section

/-- The two sides of the bipartite multigraph have equal size `m`, and
`2 * m = Fintype.card I + 1`. -/
theorem pinsEnds_side_cards {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1) :
    Fintype.card { i : I // f i = true } = Fintype.card (Option { i : I // f i = false }) ∧
    2 * Fintype.card { i : I // f i = true } = Fintype.card I + 1 := by
  have hcardL : Fintype.card (Fin 4 ⊕ B) = 4 * Fintype.card { i : I // f i = true } := by
    calc
      Fintype.card (Fin 4 ⊕ B) = ∑ _d : Fin 4 ⊕ B, 1 := by simp
      _ = ∑ d : Fin 4 ⊕ B, ∑ x : { i : I // f i = true },
            if (pinsEnds f hf he d).1 = x then 1 else 0 := by
          apply sum_congr rfl
          intro d _
          simp
      _ = ∑ x : { i : I // f i = true }, ∑ d : Fin 4 ⊕ B,
            if (pinsEnds f hf he d).1 = x then 1 else 0 := sum_comm
      _ = ∑ x : { i : I // f i = true },
            (univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).1 = x).card := by
          apply sum_congr rfl
          intro x _
          rw [card_filter]
      _ = ∑ _x : { i : I // f i = true }, 4 :=
          sum_congr rfl fun x _ => pinsEnds_card_left hu f hf he x
      _ = 4 * Fintype.card { i : I // f i = true } := by simp [Nat.mul_comm]
  have hcardR : Fintype.card (Fin 4 ⊕ B) = 4 * Fintype.card (Option { i : I // f i = false }) := by
    calc
      Fintype.card (Fin 4 ⊕ B) = ∑ _d : Fin 4 ⊕ B, 1 := by simp
      _ = ∑ d : Fin 4 ⊕ B, ∑ y : Option { i : I // f i = false },
            if (pinsEnds f hf he d).2 = y then 1 else 0 := by
          apply sum_congr rfl
          intro d _
          simp
      _ = ∑ y : Option { i : I // f i = false }, ∑ d : Fin 4 ⊕ B,
            if (pinsEnds f hf he d).2 = y then 1 else 0 := sum_comm
      _ = ∑ y : Option { i : I // f i = false },
            (univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).2 = y).card := by
          apply sum_congr rfl
          intro y _
          rw [card_filter]
      _ = ∑ _y : Option { i : I // f i = false }, 4 :=
          sum_congr rfl fun y _ => pinsEnds_card_right hu f hf he y
      _ = 4 * Fintype.card (Option { i : I // f i = false }) := by simp [Nat.mul_comm]
  have hside :
      Fintype.card { i : I // f i = true } = Fintype.card (Option { i : I // f i = false }) := by
    omega
  have hI :
      Fintype.card I =
        Fintype.card { i : I // f i = true } + Fintype.card { i : I // f i = false } := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset I))
      (p := fun i => f i = true)
    have hneg : (univ.filter fun i : I => ¬ f i = true) = univ.filter fun i : I => f i = false := by
      ext i
      simp [Bool.not_eq_true]
    rw [hneg] at h
    exact h.symm
  have hopt :
      Fintype.card (Option { i : I // f i = false }) =
        Fintype.card { i : I // f i = false } + 1 :=
    Fintype.card_option
  exact ⟨hside, by omega⟩

private def restrictColor {I : Type} (f : I → Bool)
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool) (i : I) : Bool :=
  if h : f i = true then g (.inl ⟨i, h⟩)
  else g (.inr (some ⟨i, Bool.eq_false_iff.mpr h⟩))

private theorem restrictColor_true {I : Type} (f : I → Bool)
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool)
    (x : { i : I // f i = true }) :
    restrictColor f g x.1 = g (.inl x) := by
  simp [restrictColor, x.2]

private theorem restrictColor_false {I : Type} (f : I → Bool)
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool)
    (y : { i : I // f i = false }) :
    restrictColor f g y.1 = g (.inr (some y)) := by
  have hne : f y.1 ≠ true := by
    rw [y.2]
    decide
  simp [restrictColor, hne]

private theorem cut_card_eq_outlet {I B : Type} [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool)
    (hroot : g (.inr none) = false) :
    (univ.filter fun d : Fin 4 ⊕ B =>
      g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)).card =
      outlet (lower e) (Prod.fst ∘ u) (restrictColor f g) := by
  rw [card_filter, Fintype.sum_sum_type]
  unfold outlet crossing
  rw [add_comm]
  congr 1
  · apply sum_congr rfl
    intro b _
    obtain ⟨y, hy, hpair⟩ := pinsEnds_inr_eq f hf he b
    rw [hy, ← restrictColor_true f g (pinsEnds f hf he (.inr b)).1, ← restrictColor_false f g y]
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [lower, h1, h2]
    · simp only [lower, h1, h2, ne_comm]
  · apply sum_congr rfl
    intro j _
    change (if g (.inl ⟨(u j).1, hf j⟩) ≠ g (.inr none) then 1 else 0) =
      (restrictColor f g (u j).1).toNat
    rw [hroot, ← restrictColor_true f g ⟨(u j).1, hf j⟩]
    cases restrictColor f g (u j).1 <;> rfl

private theorem color_card_eq_restrict {I : Type} [Fintype I] [DecidableEq I]
    (f : I → Bool)
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool)
    (b : Bool) :
    (univ.filter fun v => g v = b).card =
      (if g (.inr none) = b then 1 else 0) +
        (univ.filter fun i : I => restrictColor f g i = b).card := by
  rw [card_filter, card_filter, Fintype.sum_sum_type, Fintype.sum_option]
  have hL :
      (∑ x : { i : I // f i = true }, if g (.inl x) = b then 1 else 0) =
        ∑ i ∈ univ.filter (fun i : I => f i = true), if restrictColor f g i = b then 1 else 0 := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _
      exact mem_filter.mpr ⟨mem_univ _, x.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro i hi
      exact ⟨⟨i, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
    · intro x _
      rw [restrictColor_true]
  have hR :
      (∑ y : { i : I // f i = false }, if g (.inr (some y)) = b then 1 else 0) =
        ∑ i ∈ univ.filter (fun i : I => ¬ f i = true), if restrictColor f g i = b then 1 else 0 := by
    refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
    · intro y _
      exact mem_filter.mpr ⟨mem_univ _, by rw [y.2]; decide⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro i hi
      exact ⟨⟨i, Bool.eq_false_iff.mpr (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
    · intro y _
      rw [restrictColor_false]
  rw [hL, hR, add_left_comm, Finset.sum_filter_add_sum_filter_not]

private theorem pinsEnds_cut_long_root_false {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool)
    (hroot : g (.inr none) = false)
    (hT : 2 ≤ (univ.filter fun v => g v = true).card)
    (hF : 2 ≤ (univ.filter fun v => g v = false).card) :
    let c := (univ.filter fun d : Fin 4 ⊕ B =>
      g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)).card
    12 ≤ c ∨
      2 * (univ.filter fun v => g v = true).card < c ∨
      2 * (univ.filter fun v => g v = false).card < c := by
  let z := restrictColor f g
  have hTcard : (univ.filter fun v => g v = true).card =
      (univ.filter fun i : I => z i = true).card := by
    have h := color_card_eq_restrict f g true
    simpa [z, hroot] using h
  have hFcard : (univ.filter fun v => g v = false).card =
      (univ.filter fun i : I => z i = false).card + 1 := by
    have h := color_card_eq_restrict f g false
    simp only [hroot, ↓reduceIte] at h
    dsimp only [z]
    omega
  have hTne : (univ.filter fun i : I => z i = true).Nonempty :=
    card_pos.mp (by omega)
  have hFne : (univ.filter fun i : I => z i = false).Nonempty :=
    card_pos.mp (by omega)
  obtain ⟨i₁, hi₁⟩ := hTne
  obtain ⟨i₂, hi₂⟩ := hFne
  have hnc : PathSubtour.Nonconstant z := by
    refine ⟨i₁, i₂, ?_⟩
    rw [(mem_filter.mp hi₁).2, (mem_filter.mp hi₂).2]
    decide
  have hlong := hd z hnc
  rw [cut_card_eq_outlet f hf he g hroot, hTcard, hFcard]
  exact hlong

private theorem pinsEnds_cut_long {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool)
    (hT : 2 ≤ (univ.filter fun v => g v = true).card)
    (hF : 2 ≤ (univ.filter fun v => g v = false).card) :
    let c := (univ.filter fun d : Fin 4 ⊕ B =>
      g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)).card
    12 ≤ c ∨
      2 * (univ.filter fun v => g v = true).card < c ∨
      2 * (univ.filter fun v => g v = false).card < c := by
  cases hroot : g (.inr none) with
  | false => exact pinsEnds_cut_long_root_false f hf he hd g hroot hT hF
  | true =>
    let g' : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool := fun v => !g v
    have hroot' : g' (.inr none) = false := by simp [g', hroot]
    have hT' : (univ.filter fun v => g' v = true).card =
        (univ.filter fun v => g v = false).card := by
      congr 1
      ext v
      simp [g']
    have hF' : (univ.filter fun v => g' v = false).card =
        (univ.filter fun v => g v = true).card := by
      congr 1
      ext v
      simp [g']
    have hcut' :
        (univ.filter fun d : Fin 4 ⊕ B =>
          g' (.inl (pinsEnds f hf he d).1) ≠ g' (.inr (pinsEnds f hf he d).2)).card =
        (univ.filter fun d : Fin 4 ⊕ B =>
          g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)).card := by
      congr 1
      ext d
      simp only [mem_filter, mem_univ, true_and, g']
      cases g (.inl (pinsEnds f hf he d).1) <;> cases g (.inr (pinsEnds f hf he d).2) <;> decide
    have hlong :=
      pinsEnds_cut_long_root_false f hf he hd g' hroot' (by omega) (by omega)
    rw [hcut', hT', hF'] at hlong
    rcases hlong with h12 | hltF | hltT
    · exact Or.inl h12
    · exact Or.inr (Or.inr hltF)
    · exact Or.inr (Or.inl hltT)

private theorem pinsEnds_between_cut {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (A : Finset { i : I // f i = true }) (C : Finset (Option { i : I // f i = false }))
    (hlow : 2 ≤ A.card + C.card)
    (hhigh : A.card + C.card + 2 ≤ 2 * Fintype.card { i : I // f i = true }) :
    let k := (univ.filter fun d : Fin 4 ⊕ B =>
      (pinsEnds f hf he d).1 ∈ A ∧ (pinsEnds f hf he d).2 ∈ C).card
    let c := 4 * (A.card + C.card) - 2 * k
    2 * k ≤ 4 * (A.card + C.card) ∧
      (12 ≤ c ∨
        2 * (A.card + C.card) < c ∨
        2 * (2 * Fintype.card { i : I // f i = true } - (A.card + C.card)) < c) := by
  let g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool
    | .inl x => decide (x ∈ A)
    | .inr y => decide (y ∈ C)
  have hT : (univ.filter fun v => g v = true).card = A.card + C.card := by
    rw [card_filter, Fintype.sum_sum_type]
    simp [g]
  have htot :
      (univ.filter fun v => g v = true).card + (univ.filter fun v => g v = false).card =
        2 * Fintype.card { i : I // f i = true } := by
    have hsum := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset ({ i : I // f i = true } ⊕ Option { i : I // f i = false })))
      (p := fun v => g v = true)
    have hneg :
        (univ.filter fun v => ¬ g v = true) = univ.filter fun v => g v = false := by
      ext v
      simp [Bool.not_eq_true]
    have hside := (pinsEnds_side_cards hu f hf he).1
    have hcard : Fintype.card ({ i : I // f i = true } ⊕ Option { i : I // f i = false }) =
        2 * Fintype.card { i : I // f i = true } := by
      rw [Fintype.card_sum, ← hside]
      omega
    rw [hneg, card_univ, hcard] at hsum
    exact hsum
  have hF : (univ.filter fun v => g v = false).card =
      2 * Fintype.card { i : I // f i = true } - (A.card + C.card) := by
    omega
  have hdegA : (∑ d : Fin 4 ⊕ B, if (pinsEnds f hf he d).1 ∈ A then 1 else 0) = 4 * A.card := by
    calc
      (∑ d : Fin 4 ⊕ B, if (pinsEnds f hf he d).1 ∈ A then 1 else 0) =
          ∑ d : Fin 4 ⊕ B, ∑ x ∈ A, if (pinsEnds f hf he d).1 = x then 1 else 0 := by
        apply sum_congr rfl
        intro d _
        simp [sum_ite_eq']
      _ = ∑ x ∈ A, ∑ d : Fin 4 ⊕ B, if (pinsEnds f hf he d).1 = x then 1 else 0 := sum_comm
      _ = ∑ x ∈ A, (univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).1 = x).card := by
        apply sum_congr rfl
        intro x _
        rw [card_filter]
      _ = ∑ _x ∈ A, 4 := sum_congr rfl fun x _ => pinsEnds_card_left hu f hf he x
      _ = 4 * A.card := by simp [Nat.mul_comm]
  have hdegC : (∑ d : Fin 4 ⊕ B, if (pinsEnds f hf he d).2 ∈ C then 1 else 0) = 4 * C.card := by
    calc
      (∑ d : Fin 4 ⊕ B, if (pinsEnds f hf he d).2 ∈ C then 1 else 0) =
          ∑ d : Fin 4 ⊕ B, ∑ y ∈ C, if (pinsEnds f hf he d).2 = y then 1 else 0 := by
        apply sum_congr rfl
        intro d _
        simp [sum_ite_eq']
      _ = ∑ y ∈ C, ∑ d : Fin 4 ⊕ B, if (pinsEnds f hf he d).2 = y then 1 else 0 := sum_comm
      _ = ∑ y ∈ C, (univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).2 = y).card := by
        apply sum_congr rfl
        intro y _
        rw [card_filter]
      _ = ∑ _y ∈ C, 4 := sum_congr rfl fun y _ => pinsEnds_card_right hu f hf he y
      _ = 4 * C.card := by simp [Nat.mul_comm]
  have hcut_add :
      (univ.filter fun d : Fin 4 ⊕ B =>
        g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)).card +
      2 * (univ.filter fun d : Fin 4 ⊕ B =>
        (pinsEnds f hf he d).1 ∈ A ∧ (pinsEnds f hf he d).2 ∈ C).card =
      4 * (A.card + C.card) := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib, Nat.mul_add, ← hdegA, ← hdegC,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases h1 : (pinsEnds f hf he d).1 ∈ A <;> by_cases h2 : (pinsEnds f hf he d).2 ∈ C <;>
      simp [g, h1, h2]
  have hlong := pinsEnds_cut_long f hf he hd g (by omega) (by omega)
  dsimp only at hlong ⊢
  rw [hT, hF] at hlong
  have hc_eq :
      (univ.filter fun d : Fin 4 ⊕ B =>
        g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)).card =
      4 * (A.card + C.card) -
        2 * (univ.filter fun d : Fin 4 ⊕ B =>
          (pinsEnds f hf he d).1 ∈ A ∧ (pinsEnds f hf he d).2 ∈ C).card := by
    omega
  rw [hc_eq] at hlong
  exact ⟨by omega, hlong⟩

/-- When `I` has more than one child, no two edges of `pinsEnds` have the same two ends. -/
theorem pinsEnds_injective {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [Nontrivial I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (f : I → Bool)
    (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u)) :
    Function.Injective (pinsEnds f hf he) := by
  have hm2 : 2 ≤ Fintype.card { i : I // f i = true } := by
    have hI := Fintype.one_lt_card (α := I)
    have h2m := (pinsEnds_side_cards hu f hf he).2
    omega
  intro d₁ d₂ hEq
  let x := (pinsEnds f hf he d₁).1
  let y := (pinsEnds f hf he d₁).2
  obtain ⟨_, hlong⟩ := pinsEnds_between_cut hu f hf he hd {x} {y} (by simp) (by simp; omega)
  have hk1 :
      (univ.filter fun d : Fin 4 ⊕ B =>
        (pinsEnds f hf he d).1 ∈ ({x} : Finset _) ∧
        (pinsEnds f hf he d).2 ∈ ({y} : Finset _)).card ≤ 1 := by
    simp only [card_singleton] at hlong
    rcases hlong with h12 | hlt1 | hlt2 <;> omega
  have hd₁ : d₁ ∈ univ.filter fun d : Fin 4 ⊕ B =>
      (pinsEnds f hf he d).1 ∈ ({x} : Finset _) ∧ (pinsEnds f hf he d).2 ∈ ({y} : Finset _) := by
    simp [x, y]
  have hd₂ : d₂ ∈ univ.filter fun d : Fin 4 ⊕ B =>
      (pinsEnds f hf he d).1 ∈ ({x} : Finset _) ∧ (pinsEnds f hf he d).2 ∈ ({y} : Finset _) := by
    simp [x, y, hEq]
  exact Finset.card_le_one.mp hk1 d₁ hd₁ d₂ hd₂

/-- When `I` has more than one child, the four root pins meet four different children. -/
theorem pins_root_injective {I B : Type} [Fintype I] [Fintype B] [Nontrivial I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (f : I → Bool)
    (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u)) :
    Function.Injective (Prod.fst ∘ u) := by
  classical
  have hinj := pinsEnds_injective hu f hf he hd
  intro j₁ j₂ h
  have hends : pinsEnds f hf he (.inl j₁) = pinsEnds f hf he (.inl j₂) := by
    simp only [pinsEnds]
    exact Prod.ext (Subtype.ext h) rfl
  exact Sum.inl.inj (hinj hends)

private theorem pinsEnds_no_four_cycle {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (f : I → Bool)
    (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (hm4 : 4 ≤ Fintype.card { i : I // f i = true })
    {x₁ x₂ : { i : I // f i = true }} {y₁ y₂ : Option { i : I // f i = false }}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (h11 : ∃ d, pinsEnds f hf he d = (x₁, y₁))
    (h12 : ∃ d, pinsEnds f hf he d = (x₁, y₂))
    (h21 : ∃ d, pinsEnds f hf he d = (x₂, y₁))
    (h22 : ∃ d, pinsEnds f hf he d = (x₂, y₂)) : False := by
  classical
  let A : Finset { i : I // f i = true } := {x₁, x₂}
  let C : Finset (Option { i : I // f i = false }) := {y₁, y₂}
  have hA : A.card = 2 := card_pair hx
  have hC : C.card = 2 := card_pair hy
  obtain ⟨_, hlong⟩ :=
    pinsEnds_between_cut hu f hf he hd A C (by omega) (by omega)
  have hk3 :
      (univ.filter fun d : Fin 4 ⊕ B =>
        (pinsEnds f hf he d).1 ∈ A ∧ (pinsEnds f hf he d).2 ∈ C).card ≤ 3 := by
    rw [hA, hC] at hlong
    rcases hlong with h12 | hlt1 | hlt2 <;> omega
  obtain ⟨d11, hd11⟩ := h11
  obtain ⟨d12, hd12⟩ := h12
  obtain ⟨d21, hd21⟩ := h21
  obtain ⟨d22, hd22⟩ := h22
  let s : Fin 4 → Fin 4 ⊕ B := ![d11, d12, d21, d22]
  have hs_inj : Function.Injective s := by
    intro a₁ a₂ h
    have heq := congrArg (pinsEnds f hf he) h
    fin_cases a₁ <;> fin_cases a₂ <;>
      simp [s, hd11, hd12, hd21, hd22, hx, hy, hx.symm, hy.symm] at heq ⊢
  have hs_mem (a : Fin 4) :
      s a ∈ univ.filter fun d : Fin 4 ⊕ B =>
        (pinsEnds f hf he d).1 ∈ A ∧ (pinsEnds f hf he d).2 ∈ C := by
    fin_cases a <;> simp [s, A, C, hd11, hd12, hd21, hd22]
  have h4le :
      4 ≤ (univ.filter fun d : Fin 4 ⊕ B =>
        (pinsEnds f hf he d).1 ∈ A ∧ (pinsEnds f hf he d).2 ∈ C).card := by
    calc
      4 = (univ : Finset (Fin 4)).card := by simp
      _ = ((univ : Finset (Fin 4)).image s).card := (card_image_of_injective _ hs_inj).symm
      _ ≤ _ := card_le_card (image_subset_iff.mpr fun a _ => hs_mem a)
  omega

/-- A bipartite pin system with `LongCuts` and more than one child has a minimum of 25 children. -/
theorem pins_card_ge_25 {I B : Type} [Fintype I] [Fintype B] [Nontrivial I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (f : I → Bool)
    (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u)) :
    25 ≤ Fintype.card I := by
  classical
  have hinjE := pinsEnds_injective hu f hf he hd
  have hinjU := pins_root_injective hu f hf he hd
  let rootNbr : Fin 4 → { i : I // f i = true } := fun j => ⟨(u j).1, hf j⟩
  have hrootInj : Function.Injective rootNbr := fun j₁ j₂ h =>
    hinjU (congrArg Subtype.val h)
  have hm4 : 4 ≤ Fintype.card { i : I // f i = true } := by
    simpa using Fintype.card_le_of_injective rootNbr hrootInj
  let inc (j : Fin 4) : Finset (Fin 4 ⊕ B) :=
    (univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).1 = rootNbr j).erase (.inl j)
  have hinc_card (j : Fin 4) : (inc j).card = 3 := by
    have hmem : (Sum.inl j : Fin 4 ⊕ B) ∈
        univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).1 = rootNbr j := by
      simp [rootNbr, pinsEnds]
    rw [card_erase_of_mem hmem, pinsEnds_card_left hu f hf he (rootNbr j)]
  let nbr (j : Fin 4) : Finset (Option { i : I // f i = false }) :=
    (inc j).image fun d => (pinsEnds f hf he d).2
  have hnbr_card (j : Fin 4) : (nbr j).card = 3 := by
    rw [card_image_of_injOn, hinc_card j]
    intro d₁ hd₁ d₂ hd₂ h2
    have h1₁ : (pinsEnds f hf he d₁).1 = rootNbr j :=
      (mem_filter.mp (mem_of_mem_erase hd₁)).2
    have h1₂ : (pinsEnds f hf he d₂).1 = rootNbr j :=
      (mem_filter.mp (mem_of_mem_erase hd₂)).2
    exact hinjE (Prod.ext (h1₁.trans h1₂.symm) h2)
  have hnone (j : Fin 4) : none ∉ nbr j := by
    intro hmem
    obtain ⟨d, hd_inc, hd2⟩ := mem_image.mp hmem
    have hd1 : (pinsEnds f hf he d).1 = rootNbr j :=
      (mem_filter.mp (mem_of_mem_erase hd_inc)).2
    have hends : pinsEnds f hf he d = pinsEnds f hf he (.inl j) :=
      Prod.ext hd1 hd2
    have hdeq : d = .inl j := hinjE hends
    exact (ne_of_mem_erase hd_inc) hdeq
  have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin 4)) nbr := by
    intro j₁ _ j₂ _ hne
    refine disjoint_left.mpr fun y hy₁ hy₂ => ?_
    obtain ⟨d₁, hd₁, hy1⟩ := mem_image.mp hy₁
    obtain ⟨d₂, hd₂, hy2⟩ := mem_image.mp hy₂
    have hx1 : (pinsEnds f hf he d₁).1 = rootNbr j₁ :=
      (mem_filter.mp (mem_of_mem_erase hd₁)).2
    have hx2 : (pinsEnds f hf he d₂).1 = rootNbr j₂ :=
      (mem_filter.mp (mem_of_mem_erase hd₂)).2
    have hy_ne : none ≠ y := fun h => hnone j₁ (h ▸ hy₁)
    exact pinsEnds_no_four_cycle hu f hf he hd hm4
      (fun h => hne (hrootInj h)) hy_ne
      ⟨.inl j₁, rfl⟩
      ⟨d₁, Prod.ext hx1 hy1⟩
      ⟨.inl j₂, rfl⟩
      ⟨d₂, Prod.ext hx2 hy2⟩
  have hsub :
      (univ : Finset (Fin 4)).biUnion nbr ⊆
        (univ : Finset (Option { i : I // f i = false })).erase none := by
    intro y hy
    obtain ⟨j, _, hyj⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨fun h => hnone j (h ▸ hyj), mem_univ y⟩
  have h12 : 12 ≤ Fintype.card (Option { i : I // f i = false }) - 1 := by
    calc
      12 = ∑ _j : Fin 4, 3 := by simp
      _ = ∑ j : Fin 4, (nbr j).card := sum_congr rfl fun j _ => (hnbr_card j).symm
      _ = ((univ : Finset (Fin 4)).biUnion nbr).card := (card_biUnion hdisj).symm
      _ ≤ ((univ : Finset (Option { i : I // f i = false })).erase none).card :=
          card_le_card hsub
      _ = Fintype.card (Option { i : I // f i = false }) - 1 := by
          rw [card_erase_of_mem (mem_univ none), card_univ]
  have hcards := pinsEnds_side_cards hu f hf he
  omega

/-- A bipartite pin system with `LongCuts` and more than one child has four
different root children and a minimum of ten children. -/
theorem pins_order {I B : Type} [Fintype I] [Fintype B] [Nontrivial I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (f : I → Bool)
    (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u)) :
    Function.Injective (Prod.fst ∘ u) ∧ 10 ≤ Fintype.card I :=
  ⟨pins_root_injective hu f hf he hd,
    le_trans (by decide : 10 ≤ 25) (pins_card_ge_25 hu f hf he hd)⟩

#print axioms pinsEnds_side_cards
#print axioms pinsEnds_injective
#print axioms pins_root_injective
#print axioms pins_card_ge_25
#print axioms pins_order

end

end CutParityLaw
