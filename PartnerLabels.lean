import PartnerPairs
import FactorSplit

/-!
# Partner labels in 4-regular bipartite multigraphs

Each 4-regular bipartite multigraph with 4 or more edges in each cut has a
2-factor `S` without `x₀` and `y₀`.
The edges of `S` get labels `0` and `1`.
The edges of `Sᶜ` get labels `2` and `3` from `exists_two_partner_pairs`.
-/

namespace CutParityLaw

open Finset

/-- A four-label map gives different labels to incident edges at each vertex
different from `x₀` and `y₀`.
The edge `e₀` and the ports `pr j` and `pu k` have label `2`, and the other
ports at `y₀` and `x₀` have label `3`. -/
def PartnerLabels {X Y E : Type} [Fintype E]
    (ends : E → X × Y) (x₀ : X) (y₀ : Y) (e₀ : E) (pr pu : Fin 3 → E)
    (j k : Fin 3) (c : E → Fin 4) : Prop :=
  (∀ x, x ≠ x₀ → ∀ a b : E, (ends a).1 = x → (ends b).1 = x → c a = c b → a = b) ∧
  (∀ y, y ≠ y₀ → ∀ a b : E, (ends a).2 = y → (ends b).2 = y → c a = c b → a = b) ∧
  c e₀ = 2 ∧
  (∀ t, c (pr t) = if t = j then 2 else 3) ∧
  (∀ t, c (pu t) = if t = k then 2 else 3)

private lemma mem_compl_of_filter_card_zero {A E : Type} [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : E → A) (v : A) (S : Finset E)
    (hzero : (S.filter fun e => f e = v).card = 0) {e : E} (he : f e = v) :
    e ∈ Sᶜ := by
  rw [mem_compl]
  intro heS
  have hpos : 0 < (S.filter fun e' => f e' = v).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨heS, he⟩⟩
  omega

private lemma local_inj {A E : Type} [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : E → A) (v : A) (S : Finset E) (a : E → Fin 2)
    (ha : ∀ x, x ≠ v → ∀ k : Fin 2, ∃! e, e ∈ S ∧ f e = x ∧ a e = k)
    (cb : ↥(Sᶜ) → Bool) (ref : Bool)
    (hcb : ∀ x b, (univ.filter fun e : ↥(Sᶜ) => f e.1 = x ∧ cb e = b).card =
      if x = v then 2 else 1) :
    let c : E → Fin 4 := fun e =>
      if h : e ∈ Sᶜ then
        if cb ⟨e, h⟩ = ref then 2 else 3
      else
        ⟨(a e).1, by omega⟩
    ∀ x, x ≠ v → ∀ e₁ e₂ : E, f e₁ = x → f e₂ = x → c e₁ = c e₂ → e₁ = e₂ := by
  intro c x hx e₁ e₂ hf₁ hf₂ hcEq
  by_cases h₁ : e₁ ∈ Sᶜ <;> by_cases h₂ : e₂ ∈ Sᶜ
  · have hcbEq : cb ⟨e₁, h₁⟩ = cb ⟨e₂, h₂⟩ := by
      simp only [c, dif_pos h₁, dif_pos h₂] at hcEq
      cases h1 : cb ⟨e₁, h₁⟩ <;> cases h2 : cb ⟨e₂, h₂⟩ <;> cases ref <;> simp_all
    have hcard : (univ.filter fun e : ↥(Sᶜ) => f e.1 = x ∧ cb e = cb ⟨e₁, h₁⟩).card = 1 := by
      rw [hcb x (cb ⟨e₁, h₁⟩), if_neg hx]
    obtain ⟨w, _, hw⟩ := (card_filter_eq_one_iff_existsUnique _).mp hcard
    have hw₁ : (⟨e₁, h₁⟩ : ↥(Sᶜ)) = w := hw ⟨e₁, h₁⟩ ⟨mem_univ _, hf₁, rfl⟩
    have hw₂ : (⟨e₂, h₂⟩ : ↥(Sᶜ)) = w := hw ⟨e₂, h₂⟩ ⟨mem_univ _, hf₂, hcbEq.symm⟩
    exact congrArg Subtype.val (hw₁.trans hw₂.symm)
  · simp only [c, dif_pos h₁, dif_neg h₂] at hcEq
    have hlt := (a e₂).isLt
    split_ifs at hcEq <;> (have hval := congrArg Fin.val hcEq; dsimp at hval; omega)
  · simp only [c, dif_neg h₁, dif_pos h₂] at hcEq
    have hlt := (a e₁).isLt
    split_ifs at hcEq <;> (have hval := congrArg Fin.val hcEq; dsimp at hval; omega)
  · have he₁S : e₁ ∈ S := by simpa [mem_compl] using h₁
    have he₂S : e₂ ∈ S := by simpa [mem_compl] using h₂
    simp only [c, dif_neg h₁, dif_neg h₂] at hcEq
    have haEq : a e₁ = a e₂ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hcEq)
    obtain ⟨w, _, hw⟩ := ha x hx (a e₁)
    have hw₁ : e₁ = w := hw e₁ ⟨he₁S, hf₁, rfl⟩
    have hw₂ : e₂ = w := hw e₂ ⟨he₂S, hf₂, haEq.symm⟩
    exact hw₁.trans hw₂.symm

/-- Each 4-regular bipartite multigraph with 4 or more edges in each cut has two
different ports `j₁` and `j₂` at `y₀`.
Each port has a port `k` different from `0` at `x₀` and a `PartnerLabels` map. -/
theorem exists_two_partner_labels {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y]
    (ends : E → X × Y)
    (hX : ∀ x, (univ.filter fun e => (ends e).1 = x).card = 4)
    (hY : ∀ y, (univ.filter fun e => (ends e).2 = y).card = 4)
    (hcut : ∀ f : X ⊕ Y → Bool, (∃ v w, f v ≠ f w) →
      4 ≤ (univ.filter fun e => f (.inl (ends e).1) ≠ f (.inr (ends e).2)).card)
    (x₀ : X) (y₀ : Y) (e₀ : E) (pr pu : Fin 3 → E)
    (he₀ : ends e₀ = (x₀, y₀))
    (hpr : ∀ j, (ends (pr j)).2 = y₀ ∧ pr j ≠ e₀)
    (hpr_inj : Function.Injective pr)
    (hpu : ∀ k, (ends (pu k)).1 = x₀ ∧ pu k ≠ e₀)
    (hpu_inj : Function.Injective pu) :
    ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
      (∃ k₁ : Fin 3, k₁ ≠ 0 ∧ ∃ c, PartnerLabels ends x₀ y₀ e₀ pr pu j₁ k₁ c) ∧
      (∃ k₂ : Fin 3, k₂ ≠ 0 ∧ ∃ c, PartnerLabels ends x₀ y₀ e₀ pr pu j₂ k₂ c) := by
  classical
  obtain ⟨S, a, hSX, hSY, haX, haY⟩ := exists_factor_split ends hX hY hcut x₀ y₀
  have hzeroX : (S.filter fun e => (ends e).1 = x₀).card = 0 := by simpa using hSX x₀
  have hzeroY : (S.filter fun e => (ends e).2 = y₀).card = 0 := by simpa using hSY y₀
  let e₀' : ↥(Sᶜ) :=
    ⟨e₀, mem_compl_of_filter_card_zero (fun e => (ends e).1) x₀ S hzeroX (congrArg Prod.fst he₀)⟩
  let pr' : Fin 3 → ↥(Sᶜ) := fun j =>
    ⟨pr j, mem_compl_of_filter_card_zero (fun e => (ends e).2) y₀ S hzeroY (hpr j).1⟩
  let pu' : Fin 3 → ↥(Sᶜ) := fun k =>
    ⟨pu k, mem_compl_of_filter_card_zero (fun e => (ends e).1) x₀ S hzeroX (hpu k).1⟩
  let ends' : ↥(Sᶜ) → Y × X := fun e => ((ends e.1).2, (ends e.1).1)
  have he₀' : ends' e₀' = (y₀, x₀) :=
    Prod.ext (congrArg Prod.snd he₀) (congrArg Prod.fst he₀)
  have hdegY' : ∀ y, (univ.filter fun e : ↥(Sᶜ) => (ends' e).1 = y).card =
      if y = y₀ then 4 else 2 :=
    compl_right_deg ends y₀ S hY hSY
  have hdegX' : ∀ x, (univ.filter fun e : ↥(Sᶜ) => (ends' e).2 = x).card =
      if x = x₀ then 4 else 2 :=
    compl_left_deg ends x₀ S hX hSX
  have hpr' : ∀ j, (ends' (pr' j)).1 = y₀ ∧ pr' j ≠ e₀' :=
    fun j => ⟨(hpr j).1, fun h => (hpr j).2 (congrArg Subtype.val h)⟩
  have hpr'_inj : Function.Injective pr' :=
    fun _ _ h => hpr_inj (congrArg Subtype.val h)
  have hpu' : ∀ k, (ends' (pu' k)).2 = x₀ ∧ pu' k ≠ e₀' :=
    fun k => ⟨(hpu k).1, fun h => (hpu k).2 (congrArg Subtype.val h)⟩
  have hpu'_inj : Function.Injective pu' :=
    fun _ _ h => hpu_inj (congrArg Subtype.val h)
  obtain ⟨j₁, j₂, hjne, ⟨k₁, hk₁, cb₁, hcb₁⟩, ⟨k₂, hk₂, cb₂, hcb₂⟩⟩ :=
    exists_two_partner_pairs ends' y₀ x₀ e₀' pr' pu' he₀' hdegY' hdegX'
      hpr' hpr'_inj hpu' hpu'_inj 0
  have hlift : ∀ {j k : Fin 3} {cb : ↥(Sᶜ) → Bool},
      PartnerColoring ends' y₀ x₀ e₀' pr' pu' j k cb →
      ∃ c, PartnerLabels ends x₀ y₀ e₀ pr pu j k c := by
    intro j k cb hcb
    let c : E → Fin 4 := fun e =>
      if h : e ∈ Sᶜ then
        if cb ⟨e, h⟩ = cb e₀' then 2 else 3
      else
        ⟨(a e).1, by omega⟩
    refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
    · exact local_inj (fun e => (ends e).1) x₀ S a haX cb (cb e₀') hcb.2.1
    · exact local_inj (fun e => (ends e).2) y₀ S a haY cb (cb e₀') hcb.1
    · have he₀S : e₀ ∈ Sᶜ := e₀'.2
      simp only [c, dif_pos he₀S, show (⟨e₀, he₀S⟩ : ↥(Sᶜ)) = e₀' from rfl, ↓reduceIte]
    · intro t
      have hprS : pr t ∈ Sᶜ := (pr' t).2
      simp only [c, dif_pos hprS]
      by_cases ht : t = j
      · subst ht
        have hEq : cb ⟨pr t, hprS⟩ = cb e₀' := hcb.2.2.1
        simp only [hEq, ↓reduceIte]
      · have hne : cb ⟨pr t, hprS⟩ ≠ cb e₀' := hcb.ne_r he₀' hpr' hpr'_inj ht
        simp only [hne, ht, ↓reduceIte]
    · intro t
      have hpuS : pu t ∈ Sᶜ := (pu' t).2
      simp only [c, dif_pos hpuS]
      by_cases ht : t = k
      · subst ht
        have hEq : cb ⟨pu t, hpuS⟩ = cb e₀' := hcb.2.2.2
        simp only [hEq, ↓reduceIte]
      · have hne : cb ⟨pu t, hpuS⟩ ≠ cb e₀' := hcb.ne_u he₀' hpu' hpu'_inj ht
        simp only [hne, ht, ↓reduceIte]
  exact ⟨j₁, j₂, hjne, ⟨k₁, hk₁, hlift hcb₁⟩, ⟨k₂, hk₂, hlift hcb₂⟩⟩

#print axioms exists_two_partner_labels

end CutParityLaw
