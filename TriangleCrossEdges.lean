import TriangleTemplate

/-!
# Three-block tour patterns

Four patterns connect three blocks. Each end of the third block goes to a different block.
Each pattern gives three cross-edge lists for `triangle_template`.
The total cross-edge cost is at most `chargeA` plus `chargeB`.
-/

namespace RailBridge

open Finset
open scoped BigOperators

/-- Give the cross-edge charge for block `A` from `tA`. -/
noncomputable def chargeA {A B C : Type}
    (c : (A ⊕ B ⊕ C) → (A ⊕ B ⊕ C) → ℝ)
    (a0 a1 aStar : A) (bStar : B) (c0 : C) (tA : B ⊕ C) : ℝ :=
  match tA with
  | Sum.inl v =>
      4 * c (.inl a0) (.inr (.inr c0)) +
      2 * c (.inl a1) (.inr (.inl v))
  | Sum.inr z =>
      2 * c (.inl a0) (.inr (.inr c0)) +
      2 * c (.inl a1) (.inr (.inr z)) +
      2 * c (.inl aStar) (.inr (.inl bStar))

/-- Give the cross-edge charge for block `B` from `tB`. -/
noncomputable def chargeB {A B C : Type}
    (c : (A ⊕ B ⊕ C) → (A ⊕ B ⊕ C) → ℝ)
    (aStar : A) (b0 b1 bStar : B) (c1 : C) (tB : A ⊕ C) : ℝ :=
  match tB with
  | Sum.inl u =>
      4 * c (.inr (.inl b0)) (.inr (.inr c1)) +
      2 * c (.inl u) (.inr (.inl b1))
  | Sum.inr z =>
      2 * c (.inr (.inl b0)) (.inr (.inr c1)) +
      2 * c (.inr (.inl b1)) (.inr (.inr z)) +
      2 * c (.inl aStar) (.inr (.inl bStar))

/-- Give a metric tour on `A ⊕ B ⊕ C` from the four cross-edge patterns and
`triangle_template`. -/
theorem triangle_patterns
    {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {EA FA EB FB EC : Type}
    [Fintype EA] [Fintype FA] [Fintype EB] [Fintype FB] [Fintype EC]
    (a0 a1 aStar : A) (b0 b1 bStar : B) (c0 c1 : C)
    (tA : B ⊕ C) (tB : A ⊕ C)
    (c : (A ⊕ B ⊕ C) → (A ⊕ B ⊕ C) → ℝ)
    (hc_symm : ∀ u v, c u v = c v u)
    (hc_diag : ∀ u, c u u = 0)
    (hc_tri : ∀ u v w, c u w ≤ c u v + c v w)
    (r : A ⊕ B ⊕ C)
    (gA : EA → A × A) (pA : FA → A × A)
    (hgA_conn : ∀ f : A → Bool, (∀ e, f (gA e).1 = f (gA e).2) → ∀ u v, f u = f v)
    (hpA_conn : ∀ f : A → Bool, (∀ e, f (pA e).1 = f (pA e).2) → ∀ u v, f u = f v)
    (hgA_par : ∀ f : A → ZMod 2, (∑ e, (f (gA e).1 + f (gA e).2)) = f a0 + f a1)
    (gB : EB → B × B) (pB : FB → B × B)
    (hgB_conn : ∀ f : B → Bool, (∀ e, f (gB e).1 = f (gB e).2) → ∀ u v, f u = f v)
    (hpB_conn : ∀ f : B → Bool, (∀ e, f (pB e).1 = f (pB e).2) → ∀ u v, f u = f v)
    (hgB_par : ∀ f : B → ZMod 2, (∑ e, (f (gB e).1 + f (gB e).2)) = f b0 + f b1)
    (gC : EC → C × C)
    (hgC_conn : ∀ f : C → Bool, (∀ e, f (gC e).1 = f (gC e).2) → ∀ u v, f u = f v)
    (hgC_par : ∀ f : C → ZMod 2, (∑ e, (f (gC e).1 + f (gC e).2)) = f c0 + f c1) :
    ∃ l, TSPRealTours.IsTour r l ∧
      3 * TSPRealTours.pathCost c r l r ≤
        2 * ((∑ e, c (.inl (gA e).1) (.inl (gA e).2)) +
          (∑ e, c (.inl (pA e).1) (.inl (pA e).2)) +
          (∑ e, c (.inr (.inl (gB e).1)) (.inr (.inl (gB e).2))) +
          (∑ e, c (.inr (.inl (pB e).1)) (.inr (.inl (pB e).2))) +
          2 * (∑ e, c (.inr (.inr (gC e).1)) (.inr (.inr (gC e).2)))) +
          chargeA c a0 a1 aStar bStar c0 tA +
          chargeB c aStar b0 b1 bStar c1 tB := by
  let e : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) := (.inl a0, .inr (.inr c0))
  let g : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) := (.inr (.inl b0), .inr (.inr c1))
  let p : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) := (.inl aStar, .inr (.inl bStar))
  have hc_nonneg : ∀ u v, 0 ≤ c u v := fun u v => by
    have h := hc_tri u v u
    rw [hc_diag u, hc_symm v u] at h
    linarith
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  have hL : ∃ L : Fin 3 → List ((A ⊕ B ⊕ C) × (A ⊕ B ⊕ C)),
      (∀ i, edgeParity (L i) (aLift fun _ => 1) = 0) ∧
      (∀ i, edgeParity (L i) (bLift fun _ => 1) = 0) ∧
      (∀ i, edgeParity (L i) (cLift fun _ => 1) = 0) ∧
      (∀ f, edgeParity (L 0) f + edgeParity (L 1) f + edgeParity (L 2) f = 0) ∧
      (∀ (i : Fin 3) (x y z : Bool),
        (∀ x' ∈ L i,
          Sum.elim (fun _ : A => x) (Sum.elim (fun _ : B => y) (fun _ : C => z)) x'.1 =
            Sum.elim (fun _ : A => x) (Sum.elim (fun _ : B => y) (fun _ : C => z)) x'.2) →
        x = y ∧ y = z) ∧
      (∃ i, ∀ f : A → ZMod 2, edgeParity (L i) (aLift f) = f a0 + f a1) ∧
      (∃ i, ∀ f : B → ZMod 2, edgeParity (L i) (bLift f) = f b0 + f b1) ∧
      (∃ i, ∀ f : C → ZMod 2, edgeParity (L i) (cLift f) = f c0 + f c1) ∧
      (∑ i : Fin 3, edgeCost c (L i)) ≤
        chargeA c a0 a1 aStar bStar c0 tA + chargeB c aStar b0 b1 bStar c1 tB := by
    cases tA with
    | inr zA =>
      let fA : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) := (.inl a1, .inr (.inr zA))
      cases tB with
      | inr zB =>
        let hB : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) := (.inr (.inl b1), .inr (.inr zB))
        refine ⟨![[p, e, g], [e, fA, g, hB], [p, fA, hB]],
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp [edgeParity, aLift, p, e, g, fA, hB] <;> decide
        · intro i; fin_cases i <;> simp [edgeParity, bLift, p, e, g, fA, hB] <;> decide
        · intro i; fin_cases i <;> simp [edgeParity, cLift, p, e, g, fA, hB] <;> decide
        · intro f
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, edgeParity, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          ring_nf
          simp [h2, h4]
        · intro i x y z h
          fin_cases i <;> simp [p, e, g, fA, hB] at h <;>
            (cases x <;> cases y <;> cases z <;> simp at h ⊢)
        · exact ⟨1, fun f => by simp [edgeParity, aLift, e, fA, g, hB]⟩
        · exact ⟨1, fun f => by simp [edgeParity, bLift, e, fA, g, hB]⟩
        · exact ⟨0, fun f => by simp [edgeParity, cLift, p, e, g]⟩
        · rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, edgeCost, chargeA, chargeB,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            p, e, g, fA, hB]
          linarith [hc_nonneg (.inl aStar) (.inr (.inl bStar))]
      | inl uB =>
        let hB : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) := (.inl uB, .inr (.inl b1))
        refine ⟨![[hB, e, g], [e, fA, g, g], [hB, fA, g]],
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp [edgeParity, aLift, e, g, fA, hB] <;> decide
        · intro i; fin_cases i <;> simp [edgeParity, bLift, e, g, fA, hB] <;> decide
        · intro i; fin_cases i <;> simp [edgeParity, cLift, e, g, fA, hB] <;> decide
        · intro f
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, edgeParity, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          ring_nf
          simp [h2, h4]
        · intro i x y z h
          fin_cases i <;> simp [e, g, fA, hB] at h <;>
            (cases x <;> cases y <;> cases z <;> simp at h ⊢)
        · exact ⟨1, fun f => by simp [edgeParity, aLift, e, fA, g]⟩
        · exact ⟨0, fun f => by simp [edgeParity, bLift, hB, e, g, add_comm]⟩
        · exact ⟨0, fun f => by simp [edgeParity, cLift, hB, e, g]⟩
        · rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, edgeCost, chargeA, chargeB,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            e, g, fA, hB]
          linarith [hc_nonneg (.inl aStar) (.inr (.inl bStar))]
    | inl vA =>
      let fA : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) := (.inl a1, .inr (.inl vA))
      cases tB with
      | inr zB =>
        let hB : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) := (.inr (.inl b1), .inr (.inr zB))
        refine ⟨![[fA, e, g], [g, hB, e, e], [fA, hB, e]],
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp [edgeParity, aLift, e, g, fA, hB] <;> decide
        · intro i; fin_cases i <;> simp [edgeParity, bLift, e, g, fA, hB] <;> decide
        · intro i; fin_cases i <;> simp [edgeParity, cLift, e, g, fA, hB] <;> decide
        · intro f
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, edgeParity, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          ring_nf
          simp [h2, h4]
        · intro i x y z h
          fin_cases i <;> simp [e, g, fA, hB] at h <;>
            (cases x <;> cases y <;> cases z <;> simp at h ⊢)
        · exact ⟨0, fun f => by simp [edgeParity, aLift, fA, e, g, add_comm]⟩
        · exact ⟨1, fun f => by simp [edgeParity, bLift, g, hB, e]⟩
        · exact ⟨0, fun f => by simp [edgeParity, cLift, fA, e, g]⟩
        · rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, edgeCost, chargeA, chargeB,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            e, g, fA, hB]
          linarith [hc_nonneg (.inl aStar) (.inr (.inl bStar))]
      | inl uB =>
        let hB : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) := (.inl uB, .inr (.inl b1))
        refine ⟨![[fA, e, g], [hB, e, g], [fA, hB, e, e]],
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp [edgeParity, aLift, e, g, fA, hB] <;> decide
        · intro i; fin_cases i <;> simp [edgeParity, bLift, e, g, fA, hB] <;> decide
        · intro i; fin_cases i <;> simp [edgeParity, cLift, e, g, fA, hB] <;> decide
        · intro f
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, edgeParity, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          ring_nf
          simp [h2, h4]
        · intro i x y z h
          fin_cases i <;> simp [e, g, fA, hB] at h <;>
            (cases x <;> cases y <;> cases z <;> simp at h ⊢)
        · exact ⟨0, fun f => by simp [edgeParity, aLift, fA, e, g, add_comm]⟩
        · exact ⟨1, fun f => by simp [edgeParity, bLift, hB, e, g, add_comm]⟩
        · exact ⟨0, fun f => by simp [edgeParity, cLift, fA, e, g]⟩
        · rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, edgeCost, chargeA, chargeB,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            e, g, fA, hB]
          linarith [hc_nonneg (.inr (.inl b0)) (.inr (.inr c1))]
  obtain ⟨L, hevA, hevB, hevC, htotal, hconn, ha, hb, hcend, hcost⟩ := hL
  obtain ⟨l, hl, htour⟩ :=
    triangle_template L hevA hevB hevC htotal hconn a0 a1 b0 b1 c0 c1 ha hb hcend
      c hc_symm hc_diag hc_tri r gA pA hgA_conn hpA_conn hgA_par
      gB pB hgB_conn hpB_conn hgB_par gC gC hgC_conn hgC_conn hgC_par
  exact ⟨l, hl, by linarith⟩

#print axioms triangle_patterns

end RailBridge
