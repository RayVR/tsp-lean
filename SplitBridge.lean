import SplitDegrees
import DartMatching

/-!
# No bridge in the split graph

Each edge of the split graph has two darts.
The number of cut darts is equal to the number of cut edges.
No Boolean function on the split graph has a cut of size one.
-/

namespace CutParityLaw

open Finset

private theorem card_cut_darts {E V : Type} [Fintype E]
    (g : E → V × V) (f : V → Bool) :
    (univ.filter (fun a : E × Bool =>
      f (dartSite g a) = true ∧ f (dartSite g (dartRev a)) = false)).card =
    ∑ x : E, if f (g x).1 ≠ f (g x).2 then 1 else 0 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_bool]
  simp only [dartSite, dartRev, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
  cases f (g x).1 <;> cases f (g x).2 <;> decide

private theorem activeRoot_card_ge_two (k : Fin 3) : 2 ≤ (activeRoot k).card := by
  fin_cases k <;> decide

private theorem split_bridge_no_vertical {I B : Type} [Fintype I] [Fintype B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hreg : RegularShore (lower e) (Prod.fst ∘ u)) (k : Fin 3)
    (f : Option (I × Bool) → Bool)
    (hV : ∀ i : I, f (some (i, false)) = f (some (i, true)))
    (hsum : (∑ b : B,
        if f (some (splitPort (e b).1)) ≠ f (some (splitPort (e b).2)) then 1 else 0) +
      (∑ j : ↥(activeRoot k),
        if f none ≠ f (some (splitPort (u j))) then 1 else 0) = 1) :
    False := by
  let g : I → Bool := fun i => f (some (i, false))
  have hfg (p : I × Fin 4) : f (some (splitPort p)) = g p.1 := by
    unfold splitPort
    cases decide (2 ≤ p.2.val)
    · rfl
    · exact (hV p.1).symm
  have hsum' : crossing (lower e) (fun _ => 1) g +
      (∑ j : ↥(activeRoot k), if f none ≠ g (u j).1 then 1 else 0) = 1 := by
    simpa only [crossing, lower, hfg] using hsum
  by_cases hconst : ∀ i : I, g i = g (u 0).1
  · have hcross : crossing (lower e) (fun _ => 1) g = 0 := by
      unfold crossing lower
      apply sum_eq_zero
      intro b _
      simp [hconst]
    have hrootSum :
        (∑ j : ↥(activeRoot k), if f none ≠ g (u j).1 then 1 else 0) =
        if f none ≠ g (u 0).1 then (activeRoot k).card else 0 := by
      simp [hconst]
    have hcard := activeRoot_card_ge_two k
    rw [hcross, hrootSum] at hsum'
    split_ifs at hsum' <;> omega
  · push_neg at hconst
    obtain ⟨i₁, hi₁⟩ := hconst
    have hT : ∃ i, g i = true := by
      cases h0 : g (u 0).1
      · exact ⟨i₁, by cases h1 : g i₁ <;> simp_all⟩
      · exact ⟨(u 0).1, h0⟩
    have hF : ∃ i, (!g i) = true := by
      cases h0 : g (u 0).1
      · exact ⟨(u 0).1, by simp [h0]⟩
      · exact ⟨i₁, by cases h1 : g i₁ <;> simp_all⟩
    have hc1 := hreg.cut g hT
    have hc2 := hreg.cut (fun i => !g i) hF
    have hnot : crossing (lower e) (fun _ => 1) (fun i => !g i) =
        crossing (lower e) (fun _ => 1) g := by
      simp [crossing]
    have hroot4 : (∑ j : Fin 4, (g ((Prod.fst ∘ u) j)).toNat) +
        (∑ j : Fin 4, (!g ((Prod.fst ∘ u) j)).toNat) = 4 := by
      rw [← sum_add_distrib]
      have h1 (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl
      simp [h1]
    rw [outlet] at hc1
    rw [outlet, hnot] at hc2
    omega

private theorem exists_neighbor_of_half {I B : Type} [Fintype B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hint : Function.Bijective (pinList u e))
    (hroot : Function.Injective (Prod.fst ∘ u))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (f : Option (I × Bool) → Bool) (i₀ : I)
    (hagree : ∀ i, i ≠ i₀ → f (some (i, false)) = f (some (i, true)))
    (hB : ∀ b : B, f (some (splitPort (e b).1)) = f (some (splitPort (e b).2)))
    (s : Bool) :
    ∃ i' : I, i' ≠ i₀ ∧ f (some (i', false)) = f (some (i₀, s)) := by
  let p₁ : Fin 4 := if s then 2 else 0
  let p₂ : Fin 4 := if s then 3 else 1
  have hpne : p₁ ≠ p₂ := by cases s <;> decide
  have hs₁ : splitPort (i₀, p₁) = (i₀, s) := by cases s <;> rfl
  have hs₂ : splitPort (i₀, p₂) = (i₀, s) := by cases s <;> rfl
  obtain ⟨x₁, hx₁⟩ := hint.2 (i₀, p₁)
  obtain ⟨x₂, hx₂⟩ := hint.2 (i₀, p₂)
  have hmem : ∃ (b : B) (dir : Bool), splitPort (pinList u e (.inr (b, dir))) = (i₀, s) := by
    cases x₁ with
    | inr bd => exact ⟨bd.1, bd.2, by rw [hx₁, hs₁]⟩
    | inl j₁ =>
      cases x₂ with
      | inr bd => exact ⟨bd.1, bd.2, by rw [hx₂, hs₂]⟩
      | inl j₂ =>
        exfalso
        simp only [pinList] at hx₁ hx₂
        have hj : j₁ = j₂ := hroot (by simp [Function.comp_def, hx₁, hx₂])
        subst hj
        exact hpne (congrArg Prod.snd (hx₁.symm.trans hx₂))
  obtain ⟨b, dir, hbd⟩ := hmem
  have hfsplit (p : I × Fin 4) (hp : p.1 ≠ i₀) :
      f (some (splitPort p)) = f (some (p.1, false)) := by
    unfold splitPort
    cases decide (2 ≤ p.2.val)
    · rfl
    · exact (hagree p.1 hp).symm
  cases dir with
  | false =>
    simp only [pinList] at hbd
    have h1 : (e b).1.1 = i₀ := congrArg Prod.fst hbd
    have hne : (e b).2.1 ≠ i₀ := by
      intro heq
      exact hreg.loopless b (h1.trans heq.symm)
    refine ⟨(e b).2.1, hne, ?_⟩
    rw [← hfsplit (e b).2 hne, ← hB b, hbd]
  | true =>
    simp only [pinList] at hbd
    have h2 : (e b).2.1 = i₀ := congrArg Prod.fst hbd
    have hne : (e b).1.1 ≠ i₀ := by
      intro heq
      exact hreg.loopless b (heq.trans h2.symm)
    refine ⟨(e b).1.1, hne, ?_⟩
    rw [← hfsplit (e b).1 hne, hB b, hbd]

private theorem split_bridge_one_vertical {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hint : Function.Bijective (pinList u e))
    (hroot : Function.Injective (Prod.fst ∘ u))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hstrict : ∀ f : I → Bool, 2 ≤ (univ.filter fun i => f i = true).card →
      (∃ i, f i = false) → 4 < outlet (lower e) (Prod.fst ∘ u) f)
    (f : Option (I × Bool) → Bool) (i₀ : I)
    (hdiff : f (some (i₀, false)) ≠ f (some (i₀, true)))
    (hagree : ∀ i, i ≠ i₀ → f (some (i, false)) = f (some (i, true)))
    (hB : ∀ b : B, f (some (splitPort (e b).1)) = f (some (splitPort (e b).2))) :
    False := by
  let gT : I → Bool := fun i => decide (i ≠ i₀ ∧ f (some (i, false)) = true)
  let gF : I → Bool := fun i => decide (i ≠ i₀ ∧ f (some (i, false)) = false)
  let sing : I → Bool := fun i => decide (i = i₀)
  obtain ⟨iFalse, hiFalseNe, hiFalseEq⟩ :=
    exists_neighbor_of_half hint hroot hreg f i₀ hagree hB false
  obtain ⟨iTrue, hiTrueNe, hiTrueEq⟩ :=
    exists_neighbor_of_half hint hroot hreg f i₀ hagree hB true
  have hT : ∃ i, gT i = true := by
    cases h0 : f (some (i₀, false)) <;> cases h1 : f (some (i₀, true))
    · exact (hdiff (h0.trans h1.symm)).elim
    · exact ⟨iTrue, by simp [gT, hiTrueNe, hiTrueEq, h1]⟩
    · exact ⟨iFalse, by simp [gT, hiFalseNe, hiFalseEq, h0]⟩
    · exact (hdiff (h0.trans h1.symm)).elim
  have hF : ∃ i, gF i = true := by
    cases h0 : f (some (i₀, false)) <;> cases h1 : f (some (i₀, true))
    · exact (hdiff (h0.trans h1.symm)).elim
    · exact ⟨iFalse, by simp [gF, hiFalseNe, hiFalseEq, h0]⟩
    · exact ⟨iTrue, by simp [gF, hiTrueNe, hiTrueEq, h1]⟩
    · exact (hdiff (h0.trans h1.symm)).elim
  have hcardI : 4 ≤ Fintype.card I := by
    simpa using Fintype.card_le_of_injective (Prod.fst ∘ u) hroot
  let A := univ.filter fun i => gT i = true
  let B' := univ.filter fun i => gF i = true
  have hdisj : Disjoint A B' := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B', mem_filter, mem_univ, true_and, gT, gF, decide_eq_true_eq] at hiA hiB
    rw [hiA.2] at hiB
    exact Bool.noConfusion hiB.2
  have hunion : A ∪ B' = univ.erase i₀ := by
    ext i
    by_cases hi : i = i₀ <;> cases hfi : f (some (i, false)) <;>
      simp [A, B', gT, gF, hi, hfi]
  have hcardAB : A.card + B'.card = Fintype.card I - 1 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_erase_of_mem (mem_univ i₀), card_univ]
  have hlow : 9 ≤ outlet (lower e) (Prod.fst ∘ u) gT + outlet (lower e) (Prod.fst ∘ u) gF := by
    have h4T := hreg.cut gT hT
    have h4F := hreg.cut gF hF
    have hgT0 : gT i₀ = false := by simp [gT]
    have hgF0 : gF i₀ = false := by simp [gF]
    by_cases hA2 : 2 ≤ A.card
    · have h5T := hstrict gT hA2 ⟨i₀, hgT0⟩
      omega
    · have hB2 : 2 ≤ B'.card := by omega
      have h5F := hstrict gF hB2 ⟨i₀, hgF0⟩
      omega
  have hcross : crossing (lower e) (fun _ => 1) gT + crossing (lower e) (fun _ => 1) gF =
      crossing (lower e) (fun _ => 1) sing := by
    unfold crossing lower
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    by_cases h1 : (e b).1.1 = i₀ <;> by_cases h2 : (e b).2.1 = i₀
    · simp [gT, gF, sing, h1, h2]
    · cases hf2 : f (some ((e b).2.1, false)) <;> simp [gT, gF, sing, h1, h2, hf2]
    · cases hf1 : f (some ((e b).1.1, false)) <;> simp [gT, gF, sing, h1, h2, hf1]
    · have heq : f (some ((e b).1.1, false)) = f (some ((e b).2.1, false)) := by
        have hf1 : f (some (splitPort (e b).1)) = f (some ((e b).1.1, false)) := by
          unfold splitPort
          cases decide (2 ≤ (e b).1.2.val)
          · rfl
          · exact (hagree _ h1).symm
        have hf2 : f (some (splitPort (e b).2)) = f (some ((e b).2.1, false)) := by
          unfold splitPort
          cases decide (2 ≤ (e b).2.2.val)
          · rfl
          · exact (hagree _ h2).symm
        rw [← hf1, ← hf2, hB b]
      cases hf1 : f (some ((e b).1.1, false)) <;> simp [gT, gF, sing, h1, h2, heq, hf1]
  have hrootSum : (∑ j : Fin 4, (gT ((Prod.fst ∘ u) j)).toNat) +
      (∑ j : Fin 4, (gF ((Prod.fst ∘ u) j)).toNat) +
      (∑ j : Fin 4, (sing ((Prod.fst ∘ u) j)).toNat) = 4 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    have hpt (i : I) : (gT i).toNat + (gF i).toNat + (sing i).toNat = 1 := by
      by_cases hi : i = i₀ <;> cases hfi : f (some (i, false)) <;>
        simp [gT, gF, sing, hi, hfi]
    simp [hpt]
  have hsing : outlet (lower e) (Prod.fst ∘ u) sing = 4 :=
    hreg.single i₀ sing (fun v => by simp [sing])
  unfold outlet at hlow hsing
  omega

/-- No Boolean function on the split graph has one cut dart. -/
theorem split_bridge {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hint : Function.Bijective (pinList u e))
    (hroot : Function.Injective (Prod.fst ∘ u))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hstrict : ∀ f : I → Bool, 2 ≤ (univ.filter fun i => f i = true).card →
      (∃ i, f i = false) → 4 < outlet (lower e) (Prod.fst ∘ u) f)
    (k : Fin 3) :
    ∀ f : Option (I × Bool) → Bool,
      (univ.filter (fun a => f (dartSite (splitEdges u e k) a) = true ∧
        f (dartSite (splitEdges u e k) (dartRev a)) = false)).card ≠ 1 := by
  intro f hcard
  rw [card_cut_darts] at hcard
  simp only [Fintype.sum_sum_type, splitEdges] at hcard
  set cutB := ∑ b : B,
    if f (some (splitPort (e b).1)) ≠ f (some (splitPort (e b).2)) then 1 else 0
  set cutV := ∑ i : I,
    if f (some (i, false)) ≠ f (some (i, true)) then 1 else 0
  set cutR := ∑ j : ↥(activeRoot k),
    if f none ≠ f (some (splitPort (u j))) then 1 else 0
  have hVle : cutV ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hVle with hV0 | hV1
  · have hV : ∀ i : I, f (some (i, false)) = f (some (i, true)) := by
      intro i
      have hi := (Finset.sum_eq_zero_iff.mp hV0) i (mem_univ i)
      by_contra hne
      simp [hne] at hi
    exact split_bridge_no_vertical hreg k f hV (by omega)
  · have hB0 : cutB = 0 := by omega
    have hB : ∀ b : B, f (some (splitPort (e b).1)) = f (some (splitPort (e b).2)) := by
      intro b
      have hb := (Finset.sum_eq_zero_iff.mp hB0) b (mem_univ b)
      by_contra hne
      simp [hne] at hb
    have hVcard : (univ.filter fun i : I => f (some (i, false)) ≠ f (some (i, true))).card = 1 := by
      rw [Finset.card_filter]
      exact hV1
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hVcard
    have hdiff : f (some (i₀, false)) ≠ f (some (i₀, true)) := by
      have hm : i₀ ∈ univ.filter fun i : I => f (some (i, false)) ≠ f (some (i, true)) := by
        rw [hi₀]
        exact mem_singleton_self i₀
      exact (mem_filter.mp hm).2
    have hagree : ∀ i, i ≠ i₀ → f (some (i, false)) = f (some (i, true)) := by
      intro i hi
      by_contra hne
      have hm : i ∈ univ.filter fun i : I => f (some (i, false)) ≠ f (some (i, true)) :=
        mem_filter.mpr ⟨mem_univ i, hne⟩
      rw [hi₀, mem_singleton] at hm
      exact hi hm
    exact split_bridge_one_vertical hint hroot hreg hstrict f i₀ hdiff hagree hB

#print axioms split_bridge

/-- A law on even edge sets with marginal two thirds on each edge of the split graph. -/
theorem split_law {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hint : Function.Bijective (pinList u e))
    (hroot : Function.Injective (Prod.fst ∘ u))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hstrict : ∀ f : I → Bool, 2 ≤ (univ.filter fun i => f i = true).card →
      (∃ i, f i = false) → 4 < outlet (lower e) (Prod.fst ∘ u) f)
    (k : Fin 3) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (Y : Ω → B ⊕ I ⊕ ↥(activeRoot k) → Bool),
      (∀ w, 0 ≤ μ w) ∧ (∑ w, μ w = 1) ∧
      (∀ w v, Even ((univ.filter fun a =>
        dartSite (splitEdges u e k) a = v ∧ Y w a.1 = true).card)) ∧
      (∀ b, (∑ w, if Y w b then μ w else 0) = 2 / 3) := by
  have hr : Function.Involutive (dartRev (E := B ⊕ I ⊕ ↥(activeRoot k))) := by
    rintro ⟨b, t⟩
    simp [dartRev]
  obtain ⟨Ω, hΩ, μ, X, hμ, hs, hx, he, hm⟩ :=
    two_thirds_darts (dartSite (splitEdges u e k)) dartRev hr
      (split_loopless hreg.loopless k) (split_degrees hint hroot k)
      (split_bridge hint hroot hreg hstrict k)
  let Y := fun w b => X w (b, false)
  have hy (w : Ω) (z : (B ⊕ I ⊕ ↥(activeRoot k)) × Bool) : Y w z.1 = X w z := by
    rcases z with ⟨b, _ | _⟩
    · rfl
    · exact (hx w (b, false)).symm
  exact ⟨Ω, hΩ, μ, Y, hμ, hs, fun w v => by simpa only [hy] using he w v,
    fun b => hm (b, false)⟩

#print axioms split_law

end CutParityLaw
