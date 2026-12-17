import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Twin reduction for supermodular set functions

A supermodular function is nonpositive on all proper sets when twin-closed and
twin-disjoint sets satisfy the bound.
-/

namespace FractionalCuts

open Finset

/-- Bounds on twin-closed sets and twin-disjoint sets imply all proper bounds. -/
theorem twin_supermodular {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset V → ℝ) (R : Finset V)
    (hsuper : ∀ A B, F A + F B ≤ F (A ∩ B) + F (A ∪ B))
    (hpairs : ∀ S : Finset V, S.card = 2 → F S ≤ 0)
    (hcosingle : ∀ S : Finset V, S.card + 1 = Fintype.card V → F S ≤ 0)
    (htwin : ∀ S a b, a ∈ R → b ∈ R → a ∉ S → b ∉ S →
      F (insert a S) = F (insert b S))
    (hend : ∀ S, 2 ≤ S.card → S.card < Fintype.card V →
      (Disjoint S R ∨ R ⊆ S) → F S ≤ 0) :
    ∀ S, 2 ≤ S.card → S.card < Fintype.card V → F S ≤ 0 := by
  classical
  intro S hS2 hSproper
  by_contra hSnonpos
  have hSpos : 0 < F S := lt_of_not_ge hSnonpos
  let C : Finset (Finset V) :=
    univ.filter fun T => 2 ≤ T.card ∧ T.card < Fintype.card V
  have hSC : S ∈ C := mem_filter.mpr ⟨mem_univ S, hS2, hSproper⟩
  obtain ⟨T₀, hT₀C, hT₀max⟩ := exists_max_image C F ⟨S, hSC⟩
  let M : Finset (Finset V) := C.filter fun T => F T = F T₀
  have hT₀M : T₀ ∈ M := mem_filter.mpr ⟨hT₀C, rfl⟩
  obtain ⟨T, hTM, hTmin⟩ := exists_min_image M Finset.card ⟨T₀, hT₀M⟩
  obtain ⟨hTC, hTeq⟩ := mem_filter.mp hTM
  obtain ⟨hT2, hTproper⟩ := (mem_filter.mp hTC).2
  have hmax : ∀ U ∈ C, F U ≤ F T := by
    intro U hUC
    rw [hTeq]
    exact hT₀max U hUC
  have hTpos : 0 < F T := by
    rw [hTeq]
    exact hSpos.trans_le (hT₀max S hSC)
  have hT3 : 3 ≤ T.card := by
    have hne : T.card ≠ 2 := fun h => (not_lt_of_ge (hpairs T h)) hTpos
    omega
  have hTfar : T.card + 1 < Fintype.card V := by
    have hne : T.card + 1 ≠ Fintype.card V :=
      fun h => (not_lt_of_ge (hcosingle T h)) hTpos
    omega
  have hnotend : ¬ (Disjoint T R ∨ R ⊆ T) :=
    fun h => (not_lt_of_ge (hend T hT2 hTproper h)) hTpos
  have hnotdisj : ¬ Disjoint T R := fun h => hnotend (Or.inl h)
  have hnotsub : ¬ R ⊆ T := fun h => hnotend (Or.inr h)
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨a, haT, haR⟩ := hnotdisj
  obtain ⟨b, hbR, hbT⟩ := Set.not_subset.mp hnotsub
  let U := T.erase a
  let W := insert b U
  have hab : a ≠ b := fun h => hbT (h ▸ haT)
  have haU : a ∉ U := by simp [U]
  have hbU : b ∉ U := fun h => hbT (erase_subset a T h)
  have hUT : U ⊆ T := erase_subset a T
  have hUcard : U.card + 1 = T.card := by
    have hcard := card_erase_of_mem haT
    change (T.erase a).card + 1 = T.card
    omega
  have hWcard : W.card = T.card := by
    rw [show W.card = U.card + 1 by simp [W, hbU], hUcard]
  have hUC : U ∈ C := by
    refine mem_filter.mpr ⟨mem_univ U, ?_, ?_⟩
    · omega
    · omega
  have hWC : W ∈ C := by
    refine mem_filter.mpr ⟨mem_univ W, ?_, ?_⟩
    · omega
    · omega
  have hVWcard : (insert b T).card = T.card + 1 := by
    exact card_insert_of_not_mem hbT
  have hVWC : insert b T ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · omega
    · rw [hVWcard]
      exact hTfar
  have hTW : F T = F W := by
    calc
      F T = F (insert a U) := by rw [insert_erase haT]
      _ = F (insert b U) := htwin U a b haR hbR haU hbU
      _ = F W := rfl
  have hinter : T ∩ W = U := by
    ext v
    simp only [W, U, mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨hvT, rfl | ⟨hva, hvT'⟩⟩
      · exact False.elim (hbT hvT)
      · exact ⟨hva, hvT'⟩
    · rintro ⟨hva, hvT⟩
      exact ⟨hvT, Or.inr ⟨hva, hvT⟩⟩
  have hunion : T ∪ W = insert b T := by
    apply Subset.antisymm
    · intro v hv
      rcases mem_union.mp hv with hvT | hvW
      · exact mem_insert_of_mem hvT
      · rcases mem_insert.mp hvW with rfl | hvU
        · exact mem_insert_self _ T
        · exact mem_insert_of_mem (hUT hvU)
    · intro v hv
      rcases mem_insert.mp hv with rfl | hvT
      · exact mem_union_right T (mem_insert_self _ U)
      · exact mem_union_left W hvT
  have hUeq : F U = F T := by
    have hs := hsuper T W
    rw [hinter, hunion, ← hTW] at hs
    exact le_antisymm (hmax U hUC) (by linarith [hmax (insert b T) hVWC])
  have hUM : U ∈ M := mem_filter.mpr ⟨hUC, hUeq.trans hTeq⟩
  have hcard := hTmin U hUM
  omega

#print axioms twin_supermodular

end FractionalCuts
