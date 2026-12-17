import CutDictionary
import QuartetRobust

/-!
A laminar cut dictionary gives an approved limit for the robust exception count.
-/

namespace CutDictionary

open Finset TreeBalance
open TourDecomposition TourDecomposition.Quartet

variable {V k : Type*} [LinearOrder V] [Fintype V] [Fintype k]

/-- The two cuts agree on `S`. Their orientation can differ. -/
def MatchesOn (S A B : Finset V) : Prop :=
  (∀ v ∈ S, v ∈ B ↔ v ∈ A) ∨ (∀ v ∈ S, v ∈ B ↔ v ∉ A)

omit [LinearOrder V] [Fintype V] in
private theorem separates_of_matchesOn {S A B : Finset V} {u v x y : V}
    (hm : MatchesOn S A B)
    (huS : u ∈ S) (hvS : v ∈ S) (hxS : x ∈ S) (hyS : y ∈ S)
    (huA : u ∉ A) (hxA : x ∉ A) (hvA : v ∈ A) (hyA : y ∈ A) :
    SeparatesQuartet B u x v y := by
  rcases hm with hm|hm
  · exact Or.inr ⟨(fun h => huA ((hm u huS).mp h)),
      (fun h => hxA ((hm x hxS).mp h)),(hm v hvS).mpr hvA,(hm y hyS).mpr hyA⟩
  · exact Or.inl ⟨(hm u huS).mpr huA,(hm x hxS).mpr hxA,
      (fun h => (hm v hvS).mp h hvA),(fun h => (hm y hyS).mp h hyA)⟩

/-- The dictionary gives the necessary quartet margin for this tree cut. -/
private theorem marginOn_of_dictionary
    (q : V → V → ℚ) (C : k → Finset V) (p : V → ℚ) (w : k → ℚ)
    (z : OrientedPair V → ℚ) (r ε : ℚ)
    (hcert : checkCutCertificate C (fun e => q e.1.1 e.1.2) p w z r = true)
    (hlam : IsLaminar C) {S A : Finset V}
    (hsupport : S ∩ A |>.Nonempty → (S \ A).Nonempty →
      ∃ j : k, 2 * (r + ε) < w j ∧ MatchesOn S A (C j)) :
    MarginOn q S A ε := by
  intro u v x y huS hvS hxS hyS huA hxA hvA hyA hux hvy
  obtain ⟨j,hgap,hmatch⟩ := hsupport
    ⟨v,Finset.mem_inter.mpr ⟨hvS,hvA⟩⟩ ⟨u,Finset.mem_sdiff.mpr ⟨huS,huA⟩⟩
  have huv : u ≠ v := fun h => huA (h ▸ hvA)
  have hxy : x ≠ y := fun h => hxA (h ▸ hyA)
  have hsep := separates_of_matchesOn hmatch huS hvS hxS hyS huA hxA hvA hyA
  have hmargin := laminar_quartet_margin_oriented C
    (fun e => q e.1.1 e.1.2) p w z r hcert hlam hsep
    (e₁ := mkPair u x hux) (e₂ := mkPair v y hvy)
    (f₁ := mkPair u v huv) (f₂ := mkPair x y hxy)
    (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
    (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
  change 2 * w j - 4 * r ≤ q u v + q x y - q u x - q v y at hmargin
  linarith

/-- The laminar dictionary gives a limit for the robust exception count. -/
theorem robustExceptions_card_le_of_dictionary
    (q : V → V → ℚ) (hq : ∀ u v, q u v = q v u) (D : Finset V)
    (t : BinTree V) (ht : t.DisjointSubtrees) (hleaves : t.leaves = Dᶜ)
    (C : k → Finset V) (p : V → ℚ) (w : k → ℚ) (z : OrientedPair V → ℚ)
    (r ε : ℚ) (hε : 0 ≤ ε)
    (hcert : checkCutCertificate C (fun e => q e.1.1 e.1.2) p w z r = true)
    (hlam : IsLaminar C)
    (hsupport : ∀ A ∈ t.sides, (Dᶜ ∩ A).Nonempty → (Dᶜ \ A).Nonempty →
      ∃ j : k, 2 * (r + ε) < w j ∧ MatchesOn Dᶜ A (C j)) :
    (robustExceptions q ε).card ≤ D.card := by
  have hmargins : ∀ A ∈ t.sides, MarginOn q Dᶜ A ε := by
    intro A hA
    exact marginOn_of_dictionary q C p w z r ε hcert hlam (hsupport A hA)
  have hrobust := (robust_sides_iff_margin_sides (t := t) hq hε).mpr hmargins
  have hfull : ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q c Dᶜ ε →
      ∀ A ∈ (attachExceptions t).sides, StrictOn c Dᶜ A := by
    intro c hc hwithin
    apply attachExceptions_strict_sides hleaves hc
    intro A hA
    apply hrobust c hc hwithin A
    exact Finset.mem_union_left _ hA
  let a := t.leaves.min' (BinTree.leaves_nonempty t)
  have hclean : Good q Dᶜ ∧ QuartetMargin q Dᶜ ε :=
    (uniform_tree_iff_good_quartetMargin q hq Dᶜ ε hε a).mp
      ⟨attachExceptions t,attachExceptions_disjoint t ht,attachExceptions_leaves t,hfull⟩
  exact (robust_spec q ε).2 D hclean

/-- At radius zero, the cut weight must be more than `2 * r`. -/
theorem exceptions_card_le_of_dictionary
    (q : V → V → ℚ) (hq : ∀ u v, q u v = q v u) (D : Finset V)
    (t : BinTree V) (ht : t.DisjointSubtrees) (hleaves : t.leaves = Dᶜ)
    (C : k → Finset V) (p : V → ℚ) (w : k → ℚ) (z : OrientedPair V → ℚ)
    (r : ℚ) (hcert : checkCutCertificate C (fun e => q e.1.1 e.1.2) p w z r = true)
    (hlam : IsLaminar C)
    (hsupport : ∀ A ∈ t.sides, (Dᶜ ∩ A).Nonempty → (Dᶜ \ A).Nonempty →
      ∃ j : k, 2 * r < w j ∧ MatchesOn Dᶜ A (C j)) :
    (exceptions q).card ≤ D.card := by
  rw [← robust_zero q]
  apply robustExceptions_card_le_of_dictionary q hq D t ht hleaves C p w z r 0 (by norm_num)
    hcert hlam
  intro A hA hn hp
  simpa using hsupport A hA hn hp

#print axioms robustExceptions_card_le_of_dictionary
#print axioms exceptions_card_le_of_dictionary

end CutDictionary
