import BoundaryPrices.Product

/-!
# Closed parity families

An allowed family contains the even subsets of a punctured edge set.
-/

namespace RailBridge.ShorePrice
open Finset
open scoped symmDiff

variable {E : Type} [DecidableEq E]

/-- Even subsets of `A` that omit `p`. -/
def allowed (A X : Finset E) (p : E) : Finset (Finset E) :=
  ((A.erase p).powerset).filter fun T => Even (T ∩ X).card

@[simp] theorem mem_allowed {A X T : Finset E} {p : E} :
    T ∈ allowed A X p ↔ T ⊆ A.erase p ∧ Even (T ∩ X).card := by
  simp [allowed]

@[simp] theorem allowed_empty (A X : Finset E) (p : E) :
    ∅ ∈ allowed A X p := by
  simp

private theorem even_symmDiff {S T : Finset E}
    (hS : Even S.card) (hT : Even T.card) : Even (S ∆ T).card := by
  rcases hS with ⟨k,hk⟩
  rcases hT with ⟨l,hl⟩
  have hi : (S ∩ T).card ≤ (S ∪ T).card :=
    card_le_card inter_subset_union
  have hc := card_union_add_card_inter S T
  rw [symmDiff_eq_sup_sdiff_inf]
  rw [Finset.sup_eq_union,Finset.inf_eq_inter]
  rw [card_sdiff inter_subset_union]
  refine ⟨k + l - (S ∩ T).card,?_⟩
  omega

theorem allowed_xor {A X S T : Finset E} {p : E}
    (hS : S ∈ allowed A X p) (hT : T ∈ allowed A X p) :
    S ∆ T ∈ allowed A X p := by
  rw [mem_allowed] at hS hT ⊢
  constructor
  · intro e he
    rcases mem_symmDiff.mp he with he | he
    · exact hS.1 he.1
    · exact hT.1 he.1
  · have hinter : (S ∆ T) ∩ X = (S ∩ X) ∆ (T ∩ X) := by
      ext e
      simp only [mem_inter,mem_symmDiff]
      tauto
    rw [hinter]
    exact even_symmDiff hS.2 hT.2

theorem card_allowed_le {A X : Finset E} {p : E} (hp : p ∈ A) :
    (allowed A X p).card ≤ 2 ^ (A.card - 1) := by
  calc
    (allowed A X p).card ≤ ((A.erase p).powerset).card :=
      card_le_card (filter_subset _ _)
    _ = 2 ^ (A.card - 1) := by rw [card_powerset,card_erase_of_mem hp]

private theorem erase_injective_on_allowed {A X : Finset E} {p e : E}
    (heX : e ∈ X) : Set.InjOn (erase · e) (allowed A X p) := by
  intro S hS T hT heq
  change S.erase e = T.erase e at heq
  have hS' := mem_allowed.mp hS
  have hT' := mem_allowed.mp hT
  have hinter : (S ∩ X).erase e = (T ∩ X).erase e := by
    rw [← erase_inter,← erase_inter,heq]
  have he_mem : e ∈ S ↔ e ∈ T := by
    constructor
    · intro heS
      by_contra heT
      have heSX : e ∈ S ∩ X := mem_inter.mpr ⟨heS,heX⟩
      have heTX : e ∉ T ∩ X := by simp [heT]
      have hScard := card_erase_add_one heSX
      have hTcard : ((T ∩ X).erase e).card = (T ∩ X).card :=
        by simp [card_erase_eq_ite,heTX]
      have hparity : Even (((T ∩ X).erase e).card + 1) := by
        rw [← hinter,hScard]
        exact hS'.2
      rw [Nat.even_add_one] at hparity
      exact (hparity (hTcard.symm ▸ hT'.2)).elim
    · intro heT
      by_contra heS
      have heTX : e ∈ T ∩ X := mem_inter.mpr ⟨heT,heX⟩
      have heSX : e ∉ S ∩ X := by simp [heS]
      have hTcard := card_erase_add_one heTX
      have hScard : ((S ∩ X).erase e).card = (S ∩ X).card :=
        by simp [card_erase_eq_ite,heSX]
      have hparity : Even (((S ∩ X).erase e).card + 1) := by
        rw [hinter,hTcard]
        exact hT'.2
      rw [Nat.even_add_one] at hparity
      exact (hparity (hScard.symm ▸ hS'.2)).elim
  ext a
  by_cases hae : a = e
  · simpa [hae] using he_mem
  · have := congrArg (fun U : Finset E => a ∈ U) heq
    simpa [hae] using this

theorem card_allowed_le_parity {A X : Finset E} {p : E}
    (hp : p ∈ A) (hx : X ⊆ A) (hn : 2 ≤ X.card) :
    (allowed A X p).card ≤ 2 ^ (A.card - 2) := by
  obtain ⟨e,heX,hep⟩ := exists_ne_of_one_lt_card (s := X) (by omega) p
  have heA : e ∈ A := hx heX
  have heErase : e ∈ A.erase p := mem_erase.mpr ⟨hep,heA⟩
  calc
    (allowed A X p).card ≤ (((A.erase p).erase e).powerset).card := by
      apply card_le_card_of_injOn (erase · e)
      · intro T hT
        rw [mem_powerset]
        exact erase_subset_erase e (mem_allowed.mp hT).1
      · exact erase_injective_on_allowed heX
    _ = 2 ^ (A.card - 2) := by
      rw [card_powerset,card_erase_of_mem heErase,card_erase_of_mem hp]
      congr 1

#print axioms allowed_xor
#print axioms card_allowed_le_parity
end RailBridge.ShorePrice
