import DisjointCompletions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Six connected sets and one repair per edge

Split the edges into two connected sets. On either set, prescribe
membership in one half of a new connected partition. The other
set can complete both parts at once.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V} {L : Finset E}

/-- Prescribe all colors on one side of a connected partition.
This is multiple symmetric exchange when the two sides are trees. -/
theorem connected_extension (hL : Connected g L) (hR : Connected g Lᶜ) (F : Finset E) :
    ∃ T : Finset E, Connected g T ∧ Connected g Tᶜ ∧
      ∀ e ∈ L, (e ∈ T ↔ e ∈ F) := by
  have h : Connected g ((L ∩ F) ∪ (L \ F)) := by
    convert hL using 1
    ext
    simp
    tauto
  obtain ⟨A,hA,ha,hb⟩ := disjoint_completions _ _ Lᶜ h
    (connected_mono hR subset_union_right) (connected_mono hR subset_union_right)
    (fun d hd => ⟨d,by rwa [insert_erase hd]⟩)
  refine ⟨_,ha,connected_mono hb ?_,?_⟩
  · intro d hd
    apply mem_compl.mpr
    rcases mem_union.mp hd with h₁|h₂
    · obtain ⟨hl,hf⟩ := mem_sdiff.mp h₁
      simp [hf,show d ∉ A from fun h => mem_compl.mp (hA h) hl]
    obtain ⟨hl,hf⟩ := mem_sdiff.mp h₂
    simp [mem_compl.mp hl,hf]
  intro d hd
  simp [hd,show d ∉ A from fun h => mem_compl.mp (hA h) hd]

end RailBridge

namespace CutParityLaw.Six

open Finset RailBridge

abbrev Row := Fin 3 × Bool

/-- Keep the two original sets. In each other pair, change just one side. -/
def mask (p q : Bool) (x : Row) : Bool :=
  if x.1 = 0 then p ^^ x.2 else q ^^ (x.2 && (if x.1 = 1 then p else !p))

/-- Three pairs of complementary connected sets. -/
def tree (p a b : Bool) (x : Row) : Bool :=
  (if x.1 = 0 then p else if x.1 = 1 then a else b) ^^ x.2

/-- A triple consists of one original set and both extensions from that set. -/
def side (x : Row) : Bool := if x.1 = 0 then x.2 else decide (x.1 = 2)

/-- An edge has three initial uses and one repair. Each triple has two uses in total. -/
def Loads (h j : Row → ℕ) : Prop :=
  (∀ x, h x ≤ 1) ∧ (∑ x, h x) = 3 ∧ (∑ x, j x) = 1 ∧
    ∀ s : Bool, (∑ x, if side x = s then h x + j x else 0) = 2

theorem counts (p q a b : Bool) (ha : p = true → a = q) (hb : p = false → b = q) :
    Loads (fun x => (tree p a b x).toNat) (fun x => (tree p a b x ^^ mask p q x).toNat) := by
  refine ⟨fun x => (show ∀ t : Bool, t.toNat ≤ 1 by decide) (tree p a b x),?_⟩
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool]
  decide +revert

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V} {L : Finset E}

/-- Change one bit per edge in the six masks to obtain connected sets.
Each edge occurs in three of the resulting sets. -/
theorem connect (hL : Connected g L) (hR : Connected g Lᶜ) (F : Finset E) :
    ∃ H : Row → E → Bool, (∀ x, Connected g (univ.filter fun e => H x e)) ∧
      ∀ e, Loads (fun x => (H x e).toNat)
        (fun x => (H x e ^^ mask (decide (e ∈ L)) (decide (e ∈ F)) x).toNat) := by
  obtain ⟨A,hA,hA',ha⟩ := connected_extension hL hR F
  obtain ⟨B,hB,hB',hb⟩ := connected_extension hR (by simpa using hL) F
  refine ⟨fun x e => tree (decide (e ∈ L)) (decide (e ∈ A)) (decide (e ∈ B)) x,?_,?_⟩
  · rintro ⟨i,t⟩
    fin_cases i <;> cases t <;>
      simp [tree,compl_eq_univ_sdiff,sdiff_eq_filter] at hL hR hA hA' hB hB' ⊢ <;> assumption
  intro e
  apply counts
  · intro he
    exact decide_eq_decide.mpr (ha e (of_decide_eq_true he))
  intro he
  exact decide_eq_decide.mpr (hb e (mem_compl.mpr (of_decide_eq_false he)))

#print axioms RailBridge.connected_extension
#print axioms connect

end CutParityLaw.Six
