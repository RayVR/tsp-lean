import FactorTwo
import RegularMatching

/-!
# Edge split of a 2-factor in a 4-regular bipartite multigraph

Each 4-regular bipartite multigraph with 4 or more edges in each cut has a
2-factor `S` without two specified vertices `x₀` and `y₀`.
The theorem `regular_coloring` separates `S` into two matchings on the other
vertices.
The complement `Sᶜ` has degree 4 at `x₀` and `y₀` and degree 2 at all other
vertices.
-/

namespace CutParityLaw

open Finset

noncomputable section

private theorem subtype_filter_card {E : Type}
    (T : Finset E) (p : E → Prop) [DecidablePred p] :
    (univ.filter fun e : ↥T => p e.1).card = (T.filter p).card := by
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨heT, hpe⟩ := mem_filter.mp he
    exact ⟨⟨e, heT⟩, mem_filter.mpr ⟨mem_univ _, hpe⟩, rfl⟩

private theorem compl_deg {A E : Type} [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : E → A) (a₀ : A) (S : Finset E)
    (hf : ∀ a, (univ.filter fun e => f e = a).card = 4)
    (hS : ∀ a, (S.filter fun e => f e = a).card = if a = a₀ then 0 else 2)
    (a : A) :
    (univ.filter fun e : ↥(Sᶜ) => f e.1 = a).card = if a = a₀ then 4 else 2 := by
  rw [subtype_filter_card (Sᶜ) (fun e => f e = a)]
  have hsplit :=
    filter_card_add_filter_neg_card_eq_card
      (s := univ.filter fun e => f e = a) (p := fun e => e ∈ S)
  have h1 : ((univ.filter fun e => f e = a).filter fun e => e ∈ S) =
      S.filter fun e => f e = a := by
    ext e
    simp [and_comm]
  have h2 : ((univ.filter fun e => f e = a).filter fun e => e ∉ S) =
      Sᶜ.filter fun e => f e = a := by
    ext e
    simp [and_comm]
  rw [h1, h2, hf a, hS a] at hsplit
  split_ifs at hsplit ⊢ <;> omega

/-- A filter of `S` has size 1 if and only if one element of `S` obeys `p`. -/
theorem card_filter_eq_one_iff_existsUnique {α : Type} {S : Finset α}
    (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = 1 ↔ ∃! e, e ∈ S ∧ p e := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, mem_filter.mp (he ▸ mem_singleton_self e), ?_⟩
    intro e' he'
    have hmem : e' ∈ S.filter p := mem_filter.mpr he'
    rw [he, mem_singleton] at hmem
    exact hmem
  · rintro ⟨e, he, hu⟩
    refine ⟨e, ?_⟩
    ext e'
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => hu e' h, fun h => h ▸ he⟩

/-- The complement `Sᶜ` has degree 4 at `x₀` and degree 2 at each other left vertex. -/
theorem compl_left_deg {X Y E : Type} [Fintype E] [DecidableEq X] [DecidableEq E]
    (ends : E → X × Y) (x₀ : X) (S : Finset E)
    (hX : ∀ x, (univ.filter fun e => (ends e).1 = x).card = 4)
    (hSX : ∀ x, (S.filter fun e => (ends e).1 = x).card = if x = x₀ then 0 else 2)
    (x : X) :
    (univ.filter fun e : ↥(Sᶜ) => (ends e.1).1 = x).card = if x = x₀ then 4 else 2 :=
  compl_deg (fun e => (ends e).1) x₀ S hX hSX x

/-- The complement `Sᶜ` has degree 4 at `y₀` and degree 2 at each other right vertex. -/
theorem compl_right_deg {X Y E : Type} [Fintype E] [DecidableEq Y] [DecidableEq E]
    (ends : E → X × Y) (y₀ : Y) (S : Finset E)
    (hY : ∀ y, (univ.filter fun e => (ends e).2 = y).card = 4)
    (hSY : ∀ y, (S.filter fun e => (ends e).2 = y).card = if y = y₀ then 0 else 2)
    (y : Y) :
    (univ.filter fun e : ↥(Sᶜ) => (ends e.1).2 = y).card = if y = y₀ then 4 else 2 :=
  compl_deg (fun e => (ends e).2) y₀ S hY hSY y

/-- Each 2-factor without `x₀` and `y₀` separates into two matchings, with the labels
`out` on the complement of `S`. -/
theorem exists_factor_coloring {X Y E : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (ends : E → X × Y) (x₀ : X) (y₀ : Y) (S : Finset E)
    (hSX : ∀ x, (S.filter fun e => (ends e).1 = x).card = if x = x₀ then 0 else 2)
    (hSY : ∀ y, (S.filter fun e => (ends e).2 = y).card = if y = y₀ then 0 else 2)
    (out : E → Fin 2) :
    ∃ a : E → Fin 2,
      (∀ e, e ∉ S → a e = out e) ∧
      (∀ x, x ≠ x₀ → ∀ k : Fin 2, ∃! e, e ∈ S ∧ (ends e).1 = x ∧ a e = k) ∧
      (∀ y, y ≠ y₀ → ∀ k : Fin 2, ∃! e, e ∈ S ∧ (ends e).2 = y ∧ a e = k) := by
  have hmemX : ∀ e ∈ S, (ends e).1 ≠ x₀ := by
    intro e heS hex
    have hpos : 0 < (S.filter fun e' => (ends e').1 = x₀).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨heS, hex⟩⟩
    have hzero := hSX x₀
    simp only [↓reduceIte] at hzero
    omega
  have hmemY : ∀ e ∈ S, (ends e).2 ≠ y₀ := by
    intro e heS hey
    have hpos : 0 < (S.filter fun e' => (ends e').2 = y₀).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨heS, hey⟩⟩
    have hzero := hSY y₀
    simp only [↓reduceIte] at hzero
    omega
  let l : ↥S → { x : X // x ≠ x₀ } := fun e => ⟨(ends e.1).1, hmemX e.1 e.2⟩
  let r : ↥S → { y : Y // y ≠ y₀ } := fun e => ⟨(ends e.1).2, hmemY e.1 e.2⟩
  have hl : ∀ x : { x : X // x ≠ x₀ }, (univ.filter fun e : ↥S => l e = x).card = 2 := by
    intro x
    have heq : (univ.filter fun e : ↥S => l e = x) =
        univ.filter fun e : ↥S => (ends e.1).1 = x.1 := by
      ext e
      simp [l, Subtype.ext_iff]
    rw [heq, subtype_filter_card S (fun e => (ends e).1 = x.1), hSX x.1, if_neg x.2]
  have hr : ∀ y : { y : Y // y ≠ y₀ }, (univ.filter fun e : ↥S => r e = y).card = 2 := by
    intro y
    have heq : (univ.filter fun e : ↥S => r e = y) =
        univ.filter fun e : ↥S => (ends e.1).2 = y.1 := by
      ext e
      simp [r, Subtype.ext_iff]
    rw [heq, subtype_filter_card S (fun e => (ends e).2 = y.1), hSY y.1, if_neg y.2]
  obtain ⟨c, hcL, hcR⟩ := regular_coloring 2 l r hl hr
  classical
  let a : E → Fin 2 := fun e => if h : e ∈ S then c ⟨e, h⟩ else out e
  refine ⟨a, fun e he => dif_neg he, ?_, ?_⟩
  · intro x hx k
    obtain ⟨e₀, ⟨he₀l, he₀c⟩, he₀u⟩ := hcL ⟨x, hx⟩ k
    refine ⟨e₀.1, ⟨e₀.2, congrArg Subtype.val he₀l, by simp [a, e₀.2, he₀c]⟩, ?_⟩
    rintro e ⟨heS, hex, hac⟩
    have ha' : c ⟨e, heS⟩ = k := by simpa [a, heS] using hac
    exact congrArg Subtype.val (he₀u ⟨e, heS⟩ ⟨Subtype.ext hex, ha'⟩)
  · intro y hy k
    obtain ⟨e₀, ⟨he₀r, he₀c⟩, he₀u⟩ := hcR ⟨y, hy⟩ k
    refine ⟨e₀.1, ⟨e₀.2, congrArg Subtype.val he₀r, by simp [a, e₀.2, he₀c]⟩, ?_⟩
    rintro e ⟨heS, hey, hac⟩
    have ha' : c ⟨e, heS⟩ = k := by simpa [a, heS] using hac
    exact congrArg Subtype.val (he₀u ⟨e, heS⟩ ⟨Subtype.ext hey, ha'⟩)

/-- Each 4-regular bipartite multigraph with 4 or more edges in each cut has a
2-factor `S` without `x₀` and `y₀`.
The label map `a` separates `S` into two matchings and agrees with `out` on `Sᶜ`. -/
theorem exists_factor_split_with {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y]
    (ends : E → X × Y)
    (hX : ∀ x, (univ.filter fun e => (ends e).1 = x).card = 4)
    (hY : ∀ y, (univ.filter fun e => (ends e).2 = y).card = 4)
    (hcut : ∀ f : X ⊕ Y → Bool, (∃ v w, f v ≠ f w) →
      4 ≤ (univ.filter fun e => f (.inl (ends e).1) ≠ f (.inr (ends e).2)).card)
    (x₀ : X) (y₀ : Y) (out : E → Fin 2) :
    ∃ (S : Finset E) (a : E → Fin 2),
      (∀ x, (S.filter fun e => (ends e).1 = x).card = if x = x₀ then 0 else 2) ∧
      (∀ y, (S.filter fun e => (ends e).2 = y).card = if y = y₀ then 0 else 2) ∧
      (∀ e, e ∉ S → a e = out e) ∧
      (∀ x, x ≠ x₀ → ∀ k : Fin 2, ∃! e, e ∈ S ∧ (ends e).1 = x ∧ a e = k) ∧
      (∀ y, y ≠ y₀ → ∀ k : Fin 2, ∃! e, e ∈ S ∧ (ends e).2 = y ∧ a e = k) := by
  obtain ⟨S, hSX, hSY⟩ := exists_factor_two ends hX hY hcut x₀ y₀
  obtain ⟨a, hout, haX, haY⟩ := exists_factor_coloring ends x₀ y₀ S hSX hSY out
  exact ⟨S, a, hSX, hSY, hout, haX, haY⟩

/-- Each 4-regular bipartite multigraph with 4 or more edges in each cut has a
2-factor `S` without `x₀` and `y₀`.
The label map `a` gives one incident edge of `S` for each label at each other
vertex. -/
theorem exists_factor_split {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y]
    (ends : E → X × Y)
    (hX : ∀ x, (univ.filter fun e => (ends e).1 = x).card = 4)
    (hY : ∀ y, (univ.filter fun e => (ends e).2 = y).card = 4)
    (hcut : ∀ f : X ⊕ Y → Bool, (∃ v w, f v ≠ f w) →
      4 ≤ (univ.filter fun e => f (.inl (ends e).1) ≠ f (.inr (ends e).2)).card)
    (x₀ : X) (y₀ : Y) :
    ∃ (S : Finset E) (a : E → Fin 2),
      (∀ x, (S.filter fun e => (ends e).1 = x).card = if x = x₀ then 0 else 2) ∧
      (∀ y, (S.filter fun e => (ends e).2 = y).card = if y = y₀ then 0 else 2) ∧
      (∀ x, x ≠ x₀ → ∀ k : Fin 2, ∃! e, e ∈ S ∧ (ends e).1 = x ∧ a e = k) ∧
      (∀ y, y ≠ y₀ → ∀ k : Fin 2, ∃! e, e ∈ S ∧ (ends e).2 = y ∧ a e = k) := by
  obtain ⟨S, a, hSX, hSY, _, haX, haY⟩ :=
    exists_factor_split_with ends hX hY hcut x₀ y₀ (fun _ => 0)
  exact ⟨S, a, hSX, hSY, haX, haY⟩

#print axioms compl_left_deg
#print axioms compl_right_deg
#print axioms exists_factor_coloring
#print axioms exists_factor_split_with
#print axioms exists_factor_split

end

end CutParityLaw
